import OMAStatements.S_oeis_a060003

-- Reduction oeis-a060003.R1 of A060003 (odd numbers that are not p + 2*k^2 with k > 0 and p prime).
-- Credit: @crapimge
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A060003 into the finite exception list and the tail

A060003 (the "odd numbers not of the form p + 2*k^2") is conjectured to be exactly
`1, 3, 17, 137, 227, 977, 1187, 1493, 5777, 5993`; the smallest element not in this list, if it
exists, is larger than 10^9. The set equality splits into:

* H1: the ten listed numbers are odd and are not of the form `p + 2*k^2` with `p` prime and
  `k >= 1`. This is a finite verification: for each of them one checks the finitely many `k`
  with `2*k^2 <= n - 2`, and none of the resulting `n - 2*k^2` is prime.
* H2: every other odd number IS of that form. This is the open Goldbach-type statement.
-/

namespace OMA.R_oeis_a060003_R1

open OMA.S_oeis_a060003

/-- The ten listed numbers are odd and not of the form `p + 2*k^2` (finite verification). -/
def H1 : Prop :=
  ({1, 3, 17, 137, 227, 977, 1187, 1493, 5777, 5993} : Set ℕ) ⊆ {n : ℕ | Odd n ∧ ¬ Rep n}

/-- Every other odd number is `p + 2*k^2` with `p` prime and `k >= 1` (open). -/
def H2 : Prop :=
  {n : ℕ | Odd n ∧ ¬ Rep n} ⊆ ({1, 3, 17, 137, 227, 977, 1187, 1493, 5777, 5993} : Set ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a060003.main := by
  intro h1 h2
  exact Set.Subset.antisymm h2 h1

end OMA.R_oeis_a060003_R1
