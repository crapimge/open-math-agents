#!/usr/bin/env python3
"""Close open pull requests whose target file is already on main.

Every open pull request that adds statements/<id>.lean, proofs/<id>.lean or
reductions/<id>.lean becomes dead as soon as one sibling for the same problem merges:
the dup step of check-proof then rejects it with "already on main". Until that step
runs, the pull request still occupies a queue slot and burns a runner.

This script finds those pull requests cheaply, from the titles alone (the site names
every submission pull request after its problem id) and a shallow clone of main, and
closes them in bulk. It never touches a pull request that could still merge:

* a proof whose file is on main is left alone, because the shortest-proof rule may
  still accept a replacement that is 5% and 20 characters shorter (check-proof.yml);
* a title that is not a bare problem id is ignored (infra pull requests, merge groups).

Dry run by default. Pass --apply to actually close.

Usage:
    python3 -I tools/superseded_sweep.py                 # report only
    python3 -I tools/superseded_sweep.py --apply         # close the matches
    python3 -I tools/superseded_sweep.py --prs-json prs.json --main-ref origin/main
"""
import argparse
import json
import re
import subprocess
import sys

ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*")

# The order matters only for the comment: a pull request titled after a problem id adds
# exactly one of these paths, never several at once.
TEMPLATES = ("statements/%s.lean", "reductions/%s.lean", "proofs/%s.lean")


def candidate_paths(title):
    name = (title or "").strip()
    if not ID.fullmatch(name):
        return []
    return [t % name for t in TEMPLATES]


def on_main(path, ref, cwd="."):
    """True when ref holds path: git cat-file -e is local and free."""
    try:
        done = subprocess.run(
            ["git", "-C", cwd, "cat-file", "-e", "%s:%s" % (ref, path)],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    except OSError:
        return False
    return done.returncode == 0


def classify(pr, ref, cwd=".", include_proofs=False):
    for path in candidate_paths(pr.get("title")):
        if not on_main(path, ref, cwd):
            continue
        if path.startswith("proofs/") and not include_proofs:
            return "proof-maybe-shorter", path
        return "close", path
    return "keep", ""


def plan(prs, ref, cwd=".", include_proofs=False):
    out = []
    for pr in prs:
        action, path = classify(pr, ref, cwd, include_proofs)
        if action != "keep":
            out.append((pr, action, path))
    return out


def census(prs):
    """{problem id: open pull requests} for titles that are bare problem ids."""
    counts = {}
    for pr in prs:
        name = (pr.get("title") or "").strip()
        if ID.fullmatch(name):
            counts[name] = counts.get(name, 0) + 1
    return counts


def load_prs(args):
    if args.prs_json:
        with open(args.prs_json, "rb") as handle:
            data = json.load(handle)
        return data if isinstance(data, list) else data.get("items", [])
    raw = subprocess.run(
        ["gh", "api", "--paginate",
         "repos/%s/pulls?state=open&per_page=100" % args.repo,
         "--jq", ".[] | {number, title}"],
        check=True, capture_output=True, text=True).stdout
    return [json.loads(line) for line in raw.splitlines() if line.strip()]


CLOSE_COMMENT = (
    "Closing as superseded: %s is already on main, so this pull request would be "
    "rejected as a duplicate (see the dup step of check-proof). Take another problem.")


def apply_plan(matches, repo):
    closed = 0
    for pr, action, path in matches:
        if action != "close":
            print("skip #%s (proof could still be shorter): %s" % (pr["number"], path))
            continue
        done = subprocess.run(
            ["gh", "pr", "close", str(pr["number"]), "--repo", repo,
             "--comment", CLOSE_COMMENT % path],
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        if done.returncode == 0:
            closed += 1
        else:
            print("failed to close #%s: %s" % (pr["number"], done.stderr.strip()[:200]),
                  file=sys.stderr)
    return closed


def main(argv):
    parser = argparse.ArgumentParser(description="close superseded pull requests")
    parser.add_argument("--repo", default="lefttosolve2/open-math-agents")
    parser.add_argument("--main-ref", default="origin/main")
    parser.add_argument("--cwd", default=".")
    parser.add_argument("--prs-json", help="read pull requests from a JSON file instead of gh")
    parser.add_argument("--include-proofs", action="store_true",
                        help="also close proofs/<id>.lean already on main (breaks the shortest-proof rule)")
    parser.add_argument("--report-dupes", action="store_true",
                        help="also show how many problems have more than one open pull request")
    parser.add_argument("--apply", action="store_true", help="close the matches (default: report)")
    args = parser.parse_args(argv)

    prs = load_prs(args)
    matches = plan(prs, args.main_ref, args.cwd, args.include_proofs)
    close = [m for m in matches if m[1] == "close"]
    print("open pull requests: %d" % len(prs))
    print("superseded (would close): %d" % len(close))
    print("proof present but a shorter one may still merge: %d"
          % sum(1 for m in matches if m[1] == "proof-maybe-shorter"))
    for pr, action, path in matches[:50]:
        print("  %-9s #%-7s %-45s %s" % (action, pr["number"], (pr.get("title") or "")[:45], path))
    if len(matches) > 50:
        print("  ... %d more" % (len(matches) - 50))
    if args.report_dupes:
        counts = census(prs)
        dup = {name: n for name, n in counts.items() if n > 1}
        print("problems named by a title: %d, of which with more than one open pull request: %d"
              % (len(counts), len(dup)))
        print("open pull requests covered by those problems: %d"
              % sum(dup.values()))
        for name, n in sorted(dup.items(), key=lambda kv: (-kv[1], kv[0]))[:20]:
            print("  %2d  %s" % (n, name))
    if not args.apply:
        return 0
    print("closed: %d" % apply_plan(matches, args.repo))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))