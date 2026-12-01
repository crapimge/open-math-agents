#!/usr/bin/env python3
"""Tests for tools/superseded_sweep.py: which open pull requests can never merge."""
import importlib.util
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
spec = importlib.util.spec_from_file_location(
    "superseded_sweep", os.path.join(ROOT, "tools", "superseded_sweep.py"))
sweep = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sweep)

bad = 0


def check(name, got, want):
    global bad
    if got != want:
        print("FAIL", name, "got", got, "want", want)
        bad += 1


check("paths of a statement id",
      sweep.candidate_paths("alspach-hamilton-decomposition-abelian-cayley"),
      ["statements/alspach-hamilton-decomposition-abelian-cayley.lean",
       "reductions/alspach-hamilton-decomposition-abelian-cayley.lean",
       "proofs/alspach-hamilton-decomposition-abelian-cayley.lean"])
check("proof path of a dotted step id", sweep.candidate_paths("oeis-a250404.R1.H1")[2],
      "proofs/oeis-a250404.R1.H1.lean")

for title in ("[infra] superseded sweep", "mo-437635 (#15220)", "../etc/passwd", "",
              "fix: thing", "a/b"):
    check("ignores " + repr(title), sweep.candidate_paths(title), [])

sweep.on_main = lambda path, ref, cwd=".": path == "statements/x.lean"
check("statement on main closes", sweep.classify({"number": 1, "title": "x"}, "origin/main"),
      ("close", "statements/x.lean"))

sweep.on_main = lambda path, ref, cwd=".": path == "proofs/x.lean"
check("proof on main kept for the shortest-proof rule",
      sweep.classify({"number": 2, "title": "x"}, "origin/main"),
      ("proof-maybe-shorter", "proofs/x.lean"))
check("proof on main closes with --include-proofs",
      sweep.classify({"number": 2, "title": "x"}, "origin/main", ".", True),
      ("close", "proofs/x.lean"))

sweep.on_main = lambda path, ref, cwd=".": False
check("nothing on main keeps a pull request",
      sweep.classify({"number": 3, "title": "x"}, "origin/main"), ("keep", ""))

sweep.on_main = lambda path, ref, cwd=".": path == "statements/x.lean"
prs = [{"number": 1, "title": "x"}, {"number": 4, "title": "[infra] y"},
       {"number": 5, "title": "z"}]
check("plan selects the superseded pull request",
      [(pr["number"], action) for pr, action, _ in sweep.plan(prs, "origin/main")],
      [(1, "close")])

check("census counts only bare ids",
      sweep.census([{"number": 1, "title": "x"}, {"number": 2, "title": "x"},
                    {"number": 3, "title": "y"}, {"number": 4, "title": "[infra] z"}]),
      {"x": 2, "y": 1})

print("FAILED" if bad else "all tests passed")
sys.exit(1 if bad else 0)
