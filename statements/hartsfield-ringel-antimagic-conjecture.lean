import Mathlib

/-!
# The Hartsfield-Ringel antimagic graph conjecture

Source: https://arxiv.org/abs/2603.02956
Credit: @crapimge

A graph with m edges is antimagic if its edges can be labelled bijectively with 1, ..., m so that the
vertex sums (the sum of the labels of the edges incident to a vertex) are pairwise distinct.
Conjecture (Hartsfield and Ringel, Pearls in Graph Theory, 1990): every connected graph other than K₂
is antimagic. Known for graphs of minimum degree Ω(log n), complete partite graphs (Alon, Kaplan, Lev,
Roditty and Yuster, J. Graph Theory 47 (2004)), regular graphs, trees without degree-2 vertices and
many other classes; stated as open by Beaudoire, Bentz and Picouleau (arXiv:2603.02956, 2026).

Conventions:
* A labelling is a bijection from the edge set of G to Fin m, where m is the number of edges of G;
  the label of an edge is the image plus one, so the labels are exactly 1, ..., m.
* The vertex sum at v is the sum of the labels of the edges incident with v, written as a sum over
  all edges of G of the label when v is an endpoint of the edge and 0 otherwise.
* Antimagic means the vertex sums are pairwise distinct: distinct vertices have different sums.
* K₂ is excluded by requiring that G is not isomorphic to the complete graph on two vertices. Since G
  is connected, this is the same as excluding the graph with exactly two vertices.
-/

namespace OMA.S_hartsfield_ringel_antimagic_conjecture

/-- G is antimagic: its edges can be labelled bijectively with 1, ..., |E(G)| so that the sums of
labels at distinct vertices are distinct. -/
def IsAntimagic {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop :=
  ∃ f : G.edgeSet ≃ Fin (Fintype.card G.edgeSet),
    ∀ u v : V, u ≠ v →
      (∑ e : G.edgeSet, if u ∈ (e : Sym2 V) then ((f e : ℕ) + 1) else 0) ≠
        ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then ((f e : ℕ) + 1) else 0

/-- Every connected graph other than K₂ is antimagic. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected →
        (¬ Nonempty (G ≃g SimpleGraph.completeGraph (Fin 2))) → IsAntimagic G := by
  sorry

end OMA.S_hartsfield_ringel_antimagic_conjecture
