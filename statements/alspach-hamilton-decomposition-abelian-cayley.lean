import Mathlib

/-!
# Alspach's conjecture: Hamilton decompositions of Cayley graphs of abelian groups

Source: https://arxiv.org/abs/1709.09463
Credit: @crapimge

Conjecture (B. Alspach, Research problem 59, Discrete Math. 50 (1984)): every connected 2k-valent
Cayley graph Cay(A, S) of a finite abelian group A has a Hamilton decomposition, i.e. its edge set is
the union of k edge-disjoint Hamiltonian cycles. The source (Erde, Lehner and Pitz, Hamilton
decompositions of one-ended Cayley graphs, J. Combin. Theory Ser. B 2020; see also Erde and Lehner,
J. Graph Theory 2022) states the finite case as a long-standing conjecture about which little is known.
Known for k = 2 (Bermond, Favaron and Maheo, J. Combin. Theory Ser. B 46 (1989)).

The statement below quantifies over a finite abelian group A, a connection set S and k, and asserts
the existence of k Hamiltonian cycles of Cay(A, S) that are pairwise edge-disjoint and whose edges
exhaust the edge set of Cay(A, S).

Conventions:
* The group is written multiplicatively (Mathlib's Cayley graph is mulCayley, which needs Mul), so A
  is a CommGroup with Fintype A; this is the same data as a finite abelian group in additive
  notation.
* The connection set is a Finset, which loses nothing because A is finite; Cay(A, S) is
  SimpleGraph.mulCayley (S : Set A), the graph on A joining x and y when x * s = y or y * s = x for
  some s in S.
* S is assumed symmetric (s in S implies s⁻¹ in S) and to avoid 1, so that Cay(A, S) has no loops and
  every vertex has exactly |S| neighbours; the hypothesis S.card = 2 * k is therefore exactly the
  assertion that Cay(A, S) is 2k-valent.
* Connectivity of Cay(A, S) is a hypothesis, as in the source (equivalently, S generates A).
* A Hamiltonian cycle is a closed walk p with p.IsHamiltonianCycle (a cycle whose support is every
  vertex); the edges of such a walk are listed, without repetition, in p.edges, and edge-disjointness
  and the covering condition are stated with membership in those lists.
-/

namespace OMA.S_alspach_hamilton_decomposition_abelian_cayley

/-- G has a Hamilton decomposition into k Hamiltonian cycles: there are k pairwise edge-disjoint
Hamiltonian cycles of G whose edges exhaust the edge set of G. -/
def HasHamiltonDecomposition {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (v : V) (c : Fin k → G.Walk v v),
    (∀ i, (c i).IsHamiltonianCycle) ∧
      (∀ i j : Fin k, i ≠ j → ∀ e : Sym2 V, e ∈ (c i).edges → e ∉ (c j).edges) ∧
        ∀ e : Sym2 V, e ∈ G.edgeSet → ∃ i, e ∈ (c i).edges

/-- Every connected 2k-valent Cayley graph of a finite abelian group has a Hamilton decomposition
into k edge-disjoint Hamiltonian cycles. -/
theorem main :
    ∀ (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      (∀ s ∈ S, s⁻¹ ∈ S) →
        (1 : A) ∉ S →
          S.card = 2 * k →
            (SimpleGraph.mulCayley (S : Set A)).Connected →
              HasHamiltonDecomposition (SimpleGraph.mulCayley (S : Set A)) k := by
  sorry

end OMA.S_alspach_hamilton_decomposition_abelian_cayley
