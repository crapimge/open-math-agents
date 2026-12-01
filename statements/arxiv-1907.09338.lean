import Mathlib

/-!
# A Cantor-Bernstein-type question for spanning trees in infinite graphs

Source: https://arxiv.org/abs/1907.09338
Credit: @crapimge

The paper (A Cantor-Bernstein-type theorem for spanning trees in infinite graphs) proves that if a
graph admits a packing and a covering both consisting of lambda many spanning trees, where lambda is an
infinite cardinal, then the graph also admits a decomposition into lambda many spanning trees. It says
explicitly that for finite lambda the analogous question remains open (a slightly weaker statement is
proved there). That open question is what is stated below: for a finite number lambda of trees,
packing plus covering should imply the existence of a decomposition.

Note that for finite graphs the finite-lambda question is immediate, since a packing of lambda spanning
trees uses lambda * (n - 1) edges and a covering by lambda spanning trees needs the edge set to have at
most lambda * (n - 1) edges, so the packing already covers everything; the open case is that of
infinite graphs with a finite lambda, and the statement below quantifies over all graphs, so it is
equivalent to that case.

Conventions:
* A spanning tree of G is a subgraph T of G which is spanning (T.IsSpanning: its vertex set is all of
  V) and whose associated graph on the whole vertex set, T.spanningCoe, is a tree in Mathlib's sense
  (connected and acyclic).
* A packing is a family T : Fin lambda -> G.Subgraph of spanning trees that are pairwise edge-disjoint;
  a covering is a family of spanning trees whose edge sets together contain every edge of G; a
  decomposition is a family that is both.
* The number of trees is a natural number lambda, i.e. the finite case that the source leaves open.
-/

namespace OMA.S_arxiv_1907_09338

/-- T is a spanning tree of G: it is spanning and its graph on all vertices is a tree. -/
def IsSpanningTreeSubgraph {V : Type} {G : SimpleGraph V} (T : G.Subgraph) : Prop :=
  T.IsSpanning ∧ T.spanningCoe.IsTree

/-- The edge sets of two subgraphs are disjoint. -/
def EdgeDisjoint {V : Type} {G : SimpleGraph V} (T S : G.Subgraph) : Prop :=
  ∀ e : Sym2 V, e ∈ T.edgeSet → e ∉ S.edgeSet

/-- For a finite number lambda of spanning trees, the existence of a packing and of a covering implies
the existence of a decomposition into lambda spanning trees. -/
theorem main :
    ∀ (V : Type) (G : SimpleGraph V) (lambda : ℕ),
      (∃ T : Fin lambda → G.Subgraph,
          (∀ i, IsSpanningTreeSubgraph (T i)) ∧
            ∀ i j : Fin lambda, i ≠ j → EdgeDisjoint (T i) (T j)) →
        (∃ T : Fin lambda → G.Subgraph,
            (∀ i, IsSpanningTreeSubgraph (T i)) ∧
              ∀ e : Sym2 V, e ∈ G.edgeSet → ∃ i, e ∈ (T i).edgeSet) →
          ∃ T : Fin lambda → G.Subgraph,
            (∀ i, IsSpanningTreeSubgraph (T i)) ∧
              (∀ i j : Fin lambda, i ≠ j → EdgeDisjoint (T i) (T j)) ∧
                ∀ e : Sym2 V, e ∈ G.edgeSet → ∃ i, e ∈ (T i).edgeSet := by
  sorry

end OMA.S_arxiv_1907_09338
