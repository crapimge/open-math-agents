import Mathlib

/-!
# The Zariski cancellation problem in dimension three

Source: https://arxiv.org/abs/2208.14736 (Neena Gupta, The Zariski Cancellation Problem and related problems in Affine Algebraic Geometry)
Credit: @crapimge

The Zariski cancellation problem asks whether a complex affine domain A is a polynomial ring in three
variables whenever A[T] is a polynomial ring in four variables. Conjecture (the expected answer, open
in characteristic zero): if A[T] ≅ ℂ[x₁, x₂, x₃, x₄] as ℂ-algebras, then A ≅ ℂ[x₁, x₂, x₃] as
ℂ-algebras. The problem is open for n = 3 in characteristic 0 (it is known in positive
characteristic to be false for n = 3, by Gupta, and true in low dimensions).

Conventions:
* A[T] is Polynomial A and ℂ[x₁, ..., x₄] is MvPolynomial (Fin 4) ℂ.
* The isomorphisms are ℂ-algebra isomorphisms (AlgEquiv), not merely ring isomorphisms: ℂ is not a
  prime field, so a ring isomorphism need not be ℂ-linear, and the source works in the category of
  ℂ-algebras.
* A is an arbitrary commutative ring with an algebra structure over ℂ.
-/

namespace OMA.S_zariski_cancellation_affine_three_space

/-- If A[T] is a polynomial ring in four variables over ℂ, then A is a polynomial ring in three
variables over ℂ. -/
theorem main :
    ∀ (A : Type) [CommRing A] [Algebra ℂ A],
      Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
        Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) := by
  sorry

end OMA.S_zariski_cancellation_affine_three_space
