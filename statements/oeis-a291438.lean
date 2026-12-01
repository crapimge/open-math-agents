import Mathlib

/-!
# The least even k for which k * 3 ^ m + 1 is always composite (OEIS A291438)

Source: https://oeis.org/A291438
Credit: @crapimge

A291438 is the sequence whose n-th term is the smallest prime of the form (2*n) * 3 ^ m + 1 for some
m >= 0, or -1 if no such prime exists. Its comment records the conjecture: there exist even integers
2 * n such that (2 * n) * 3 ^ m + 1 is always composite, and the smallest such integer is conjectured
to be 125050976086 = A123159(3); consequently a(62525488043) = -1.

The statement below asserts that conjecture: 125050976086 is the least positive even k such that
k * 3 ^ m + 1 is composite for every m >= 0.

Conventions:
* The conjecture has two halves, both stated: (i) for k = 125050976086 no value of m gives a prime,
  and (ii) every positive even k below 125050976086 does give a prime for some m. Part (ii) is the
  minimality content of the words `the smallest one`.
* Only positive even k are considered, matching the entry, where the even integers in question are
  2 * n with n >= 1; the value k = 0 is excluded by 0 < k.
* The consequence recorded in the entry, a(62525488043) = -1, is exactly part (i) rewritten with
  2 * 62525488043 = 125050976086.
* Primality is Nat.Prime applied to k * 3 ^ m + 1 as a natural number.
-/

namespace OMA.S_oeis_a291438

/-- 125050976086 is the least positive even k such that k * 3 ^ m + 1 is composite for every m. -/
theorem main :
    (∀ m : ℕ, ¬ (125050976086 * 3 ^ m + 1).Prime) ∧
      ∀ k : ℕ, 0 < k → Even k → k < 125050976086 → ∃ m : ℕ, (k * 3 ^ m + 1).Prime := by
  sorry

end OMA.S_oeis_a291438
