import Mathlib

/-!
# The flatness constant of three-dimensional hollow convex bodies

Source: https://lefttosolve.com/p/flatness-constant-dimension-three (the conjecture as stated on the problem page)
(An earlier version of this file cited arXiv:2602.11724 here; that id is a software-engineering paper, not this problem.)
Credit: @crapimge

The flatness constant Flt(d) is the supremum of the lattice width of hollow convex bodies in ℝᵈ, a
convex body being hollow when it contains no lattice point in its interior. Conjecture: Flt(3) = 2 + √2,
i.e. every hollow convex body in ℝ³ has lattice width at most 2 + √2. The value 2 + √2 is attained, and
the corresponding statement in dimension 2 (Flt(2) = 1 + 2/√3) is known.

Conventions:
* The ambient lattice is ℤ³ inside ℝ³, and a lattice direction is a primitive integer vector u, i.e.
  one whose coordinates have gcd 1.
* A convex body is taken to be a convex subset of ℝ³ with nonempty interior that is bounded
  (Bornology.IsBounded); the
  width in direction u is the difference between the supremum and the infimum of the linear functional
  x ↦ Σᵢ uᵢ xᵢ on K, and the lattice width of K is the minimum of these widths over primitive u.
* Hollow means that no point of the interior of K is a lattice point.
-/

namespace OMA.S_flatness_constant_dimension_three

/-- An integer vector is primitive when its coordinates have gcd 1. -/
def IsPrimitive (u : Fin 3 → ℤ) : Prop :=
  Int.gcd (u 0) (Int.gcd (u 1) (u 2)) = 1

/-- The width of K in the lattice direction u. -/
noncomputable def widthInDirection (K : Set (Fin 3 → ℝ)) (u : Fin 3 → ℤ) : ℝ :=
  sSup ((fun x : Fin 3 → ℝ => ∑ i : Fin 3, (u i : ℝ) * x i) '' K) -
    sInf ((fun x : Fin 3 → ℝ => ∑ i : Fin 3, (u i : ℝ) * x i) '' K)

/-- Every hollow convex body in ℝ³ has lattice width at most 2 + √2. -/
theorem main :
    ∀ K : Set (Fin 3 → ℝ),
      Convex ℝ K →
        (interior K).Nonempty →
          Bornology.IsBounded K →
            (∀ x ∈ interior K, ¬ ∃ z : Fin 3 → ℤ, x = fun i => (z i : ℝ)) →
              ∃ u : Fin 3 → ℤ, IsPrimitive u ∧ widthInDirection K u ≤ 2 + Real.sqrt 2 := by
  sorry

end OMA.S_flatness_constant_dimension_three
