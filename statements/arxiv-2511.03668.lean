import Mathlib

/-!
# Borsuk's conjecture for two-distance sets

Source: https://arxiv.org/abs/2511.03668
Credit: @crapimge

Borsuk conjectured that every bounded set S in Euclidean d-space can be covered by d + 1 sets of
diameter smaller than the diameter of S; this fails in general for large d (Kahn and Kalai, later
Bondarenko and Jenrich down to d = 64). Musin's note (Borsuk's conjecture for two-distance sets and
its equivalent formulation for graphs, arXiv:2511.03668) isolates the case of two-distance sets, i.e.
finite sets in which the distance between distinct points takes only two values, and observes that the
conjecture remains open for dimensions from 4 to 63 (it is true for d = 2, 3, and Bondarenko's
counterexamples are two-distance sets, so the unrestricted statement is false from d = 64 on).

The statement below asserts the conjecture in exactly that open range: for 4 <= d <= 63, every
two-distance set in d-dimensional Euclidean space is covered by at most d + 1 of its subsets, each of
diameter strictly smaller than the diameter of the whole set.

Conventions:
* Euclidean d-space is the function space Fin d -> R with the usual distance, so that a finite point
  set is a Finset (Fin d -> R).
* The diameter of a finite point set is the supremum of the pairwise distances, written with sSup so
  that no nonemptiness hypothesis is needed (the diameter of the empty set is 0, which is irrelevant
  here).
* A two-distance set is a finite set in which the distance between two distinct points takes exactly
  two positive values; the two distances are required to be positive and distinct.
* The covering is by subsets of S (each part is contained in S), and each part must have all of its
  pairwise distances strictly below the diameter of S, which is the paper's `diameter smaller than the
  diameter of S`.
* The range 4 <= d <= 63 is the range the source reports as open; for d >= 64 the assertion is false
  (two-distance counterexamples), so the range restriction is part of the conjecture and not a
  weakening introduced here.
-/

namespace OMA.S_arxiv_2511_03668

/-- The diameter of a finite set of points in Euclidean d-space. -/
noncomputable def diam {d : ℕ} (S : Finset (Fin d → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, r = dist x y}

/-- A finite point set is a two-distance set if the distance between distinct points takes exactly two
positive values. Both values must occur: without the two last conjuncts a set with fewer than three points
(or an empty set) would satisfy the definition vacuously, its diameter would be zero, and the statement
below would be refutable rather than open. -/
def IsTwoDistance {d : ℕ} (S : Finset (Fin d → ℝ)) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = a ∨ dist x y = b) ∧
      (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y = a) ∧
        (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y = b)

/-- Borsuk's conjecture for two-distance sets, in the range of dimensions where it is open: every
two-distance set in d-dimensional Euclidean space, for 4 <= d <= 63, is covered by at most d + 1
subsets each of diameter smaller than the diameter of the set. -/
theorem main :
    ∀ (d : ℕ) (S : Finset (Fin d → ℝ)),
      4 ≤ d →
        d ≤ 63 →
          IsTwoDistance S →
            ∃ (m : ℕ) (P : Fin m → Finset (Fin d → ℝ)),
              m ≤ d + 1 ∧
                (∀ i, P i ⊆ S) ∧
                  (∀ i, ∀ x ∈ P i, ∀ y ∈ P i, dist x y < diam S) ∧
                    ∀ x ∈ S, ∃ i, x ∈ P i := by
  sorry

end OMA.S_arxiv_2511_03668
