import Mathlib

/-!
# Sierksma's conjecture on the number of Tverberg partitions

Source: https://arxiv.org/abs/2604.18485
Credit: @crapimge

A Tverberg partition of a finite point set S in R^d is an unordered partition of S into r nonempty
parts whose convex hulls have a common point. Tverberg's theorem guarantees the existence of one such
partition when S has (r - 1)(d + 1) + 1 points. Sierksma's conjecture (1979, the Dutch cheese problem)
is the quantitative refinement: every set of (r - 1)(d + 1) + 1 points in R^d has at least
((r - 1)!)^d Tverberg partitions. The bound is attained (White; Bukh, Loh and Nivasch; Por), it is
known for r = 2 and d = 1, and the only verified non-trivial case is d = 2, r = 3 (Hell 2008, with an
elementary proof by Soberon, arXiv:2604.18485, who notes that the conjecture has remained open for
almost fifty years).

The statement below asserts Sierksma's conjecture.

Conventions:
* A point set is a Finset of points of Euclidean d-space Fin d -> R, so its points are distinct and
  the count (r - 1)(d + 1) + 1 refers to that many distinct points.
* A Tverberg partition is a Finset of parts (itself a Finset of Finsets of points) such that the
  parts are nonempty, contained in S, pairwise disjoint, cover S, and the intersection of their convex
  hulls is nonempty. Unordered partitions are counted, matching the source.
* The number of Tverberg partitions is the cardinality of the subtype of such partitions, and the
  lower bound ((r - 1)!)^d is computed in the natural numbers.
* The hypotheses 1 <= d and 2 <= r are the non-degenerate cases in which the conjecture is stated
  (for r = 1 the bound is 1 and the statement is trivial; the source discusses r >= 2).
-/

namespace OMA.S_sierksma_tverberg_partitions_conjecture

/-- P is a Tverberg partition of S into r parts: r nonempty parts that partition S and whose convex
hulls have a common point. -/
def IsTverbergPartition {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℕ)
    (P : Finset (Finset (Fin d → ℝ))) : Prop :=
  P.card = r ∧
    (∀ A ∈ P, A.Nonempty) ∧
      (∀ A ∈ P, A ⊆ S) ∧
        (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
          (∀ x ∈ S, ∃ A ∈ P, x ∈ A) ∧
            (⋂ A ∈ P, convexHull ℝ (A : Set (Fin d → ℝ))).Nonempty

/-- Sierksma's conjecture: a set of (r - 1)(d + 1) + 1 points in R^d has at least ((r - 1)!)^d
Tverberg partitions. -/
theorem main :
    ∀ (d r : ℕ) (S : Finset (Fin d → ℝ)),
      1 ≤ d →
        2 ≤ r →
          S.card = (r - 1) * (d + 1) + 1 →
            ((r - 1).factorial) ^ d ≤
              Nat.card {P : Finset (Finset (Fin d → ℝ)) // IsTverbergPartition S r P} := by
  sorry

end OMA.S_sierksma_tverberg_partitions_conjecture
