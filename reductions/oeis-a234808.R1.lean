import OMAStatements.S_oeis_a234808

-- Reduction oeis-a234808.R1 of A234808: a(n) = |{0 < k < n: p = k + phi(n-k) and 2*n - p are both prime}|, where phi(.) is Euler totient.
-- Credit: @crapimge
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A234808 at n = 8

The conjecture is that the set of positive n with no admissible k (that is, with
a(n) = 0) is exactly {1, 8}. The split below separates the two halves of the result:

* H1 is the finite statement, covering n ≤ 8: among 0 < n ≤ 8 exactly n = 1 and
  n = 8 have no such k. It is decided by computation (Nat.totient and Nat.Prime at
  numerals).
* H2 is the tail: every n > 8 has an admissible k. This is the hard part; it asks,
  for a prime p = k > 3, that both p + phi(n - p) and 2n - p are prime, so in
  particular it contains a Goldbach-type statement about 2n - p.
-/

namespace OMA.R_oeis_a234808_R1

/-- Finite range n ≤ 8: only 1 and 8 have no admissible k. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 8 →
    ((0 < n ∧ ¬ ∃ k : ℕ, 0 < k ∧ k < n ∧ (k + Nat.totient (n - k)).Prime ∧
      (2 * n - (k + Nat.totient (n - k))).Prime) ↔ n ∈ ({1, 8} : Set ℕ))

/-- Tail n > 8: every such n has an admissible k (this implies Goldbach). -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧
    (k + Nat.totient (n - k)).Prime ∧ (2 * n - (k + Nat.totient (n - k))).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234808.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_ofPred_eq]
  by_cases hn : n ≤ 8
  · exact h1 n hn
  · have hn8 : 8 < n := by omega
    constructor
    · rintro ⟨_, hno⟩
      exact absurd (h2 n hn8) hno
    · intro hmem
      exfalso
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl <;> omega

end OMA.R_oeis_a234808_R1
