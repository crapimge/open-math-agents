import Mathlib

/-!
# Higman's PORC conjecture on the number of groups of order pⁿ

Source: https://doi.org/10.1112/plms/s3-10.1.566
Credit: @crapimge

Conjecture (G. Higman, Enumerating p-groups II: problems whose solution is PORC, Proc. London Math.
Soc. 10 (1960)): for each fixed n, the number f(pⁿ) of isomorphism classes of groups of order pⁿ is
PORC (polynomial on residue classes) in the prime p, i.e. there are N ≥ 1 and polynomials f₀, ...,
f_{N-1} such that f(pⁿ) = f_{p mod N}(p) for all primes p. Higman proved the analogous statement for
groups of p-class 2. Known for n ≤ 7; open from n = 8 on (Vaughan-Lee, On Graham Higman's famous
PORC paper, Int. J. Group Theory 1 (2012)).

Conventions:
* A group of order N is bundled as a structure with an explicit finite carrier, its Fintype and Group
  structures and a proof that the carrier has N elements; Nat.card is the cardinality of the carrier.
* Two such groups are isomorphic when their carriers are related by a multiplicative equivalence;
  f(N) is the number of isomorphism classes, i.e. the cardinality of the quotient of the type of
  groups of order N by that relation. Since there are finitely many groups of order N, this
  cardinality is finite and Nat.card computes it.
* PORC is stated literally: there are N ≥ 1 and polynomials with rational coefficients
  f₀, ..., f_{N-1}, indexed by Fin N, such that for every prime p the value f_{p mod N}(p) equals
  f(pⁿ). Polynomials with rational coefficients are used because PORC polynomials need not be
  integer-valued.
* The statement is made for every n, including n = 0, where the only group of order 1 is trivial and
  the count is constantly 1.
-/

namespace OMA.S_higman_porc_conjecture

/-- A group of order N: a carrier type with a Fintype structure, a Group structure, and N elements. -/
structure GroupOfOrder (N : ℕ) where
  carrier : Type
  isFintype : Fintype carrier
  isGroup : Group carrier
  card_eq : Nat.card carrier = N

/-- Two groups of order N are isomorphic when their carriers are multiplicatively equivalent. -/
def GroupOfOrder.IsIso {N : ℕ} (G H : GroupOfOrder N) : Prop :=
  letI := G.isGroup
  letI := H.isGroup
  Nonempty (G.carrier ≃* H.carrier)

/-- f(N), the number of isomorphism classes of groups of order N. -/
noncomputable def numberOfGroupsOfOrder (N : ℕ) : ℕ :=
  Nat.card (Quot (fun G H : GroupOfOrder N => GroupOfOrder.IsIso G H))

/-- For each fixed n, the number of groups of order pⁿ is a PORC function of the prime p. -/
theorem main :
    ∀ n : ℕ,
      ∃ (N : ℕ) (hN : 0 < N) (f : Fin N → Polynomial ℚ),
        ∀ p : ℕ,
          Nat.Prime p →
            (f ⟨p % N, Nat.mod_lt p hN⟩).eval (p : ℚ) = (numberOfGroupsOfOrder (p ^ n) : ℚ) := by
  sorry

end OMA.S_higman_porc_conjecture
