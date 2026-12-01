import Mathlib

/-!
# The orientable 5-cycle double cover conjecture (Archdeacon, Jaeger)

Source: https://arxiv.org/abs/2607.16356
Credit: @crapimge

Conjecture (Archdeacon, J. Graph Theory 8 (1984); Jaeger, Nowhere-zero flow problems, 1988): every
bridgeless graph has an orientable 5-cycle double cover, i.e. five even subgraphs covering every edge
exactly twice that can be oriented so that each is balanced (in-degree = out-degree at every vertex)
and the two subgraphs containing an edge traverse it in opposite directions. It is among the strongest
forms of the cycle double cover conjecture; verified for all snarks on at most 36 vertices (Brinkmann,
Goedgebeur, Hägglund and Markström, arXiv:1206.6690).

Conventions:
* The five members of the cover are subgraphs H i of G (i : Fin 5), and the orientations are given as
  functions o i sending an edge of H i to one of its endpoints, the tail of the oriented edge.
* Balanced at v means: the number of edges of H i with tail v equals the number of edges of H i with
  head v, where an edge has head v when it is incident with v but its tail is not v.
* Even means every vertex is incident with an even number of edges of H i.
* Every edge of G lies in exactly two of the five subgraphs.
* The two subgraphs containing an edge traverse it in opposite directions: for distinct i and j and an
  edge e lying in both H i and H j, the tails o i e and o j e differ (an edge has exactly two
  endpoints, so different tails means opposite directions).
* Cardinalities of sets of edges are taken with Set.ncard, which needs no finiteness hypothesis; the
  statement is nevertheless made for finite graphs, the setting in which the conjecture is open and
  in which it has been verified for all snarks on at most 36 vertices.
-/

namespace OMA.S_orientable_five_cycle_double_cover

/-- An orientation of the subgraph H of G is balanced when every vertex is the tail of as many edges
as it is the head of. -/
def IsBalancedOrientation {V : Type} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ o : H.edgeSet → V,
    (∀ e : H.edgeSet, o e ∈ (e : Sym2 V)) ∧
      ∀ v : V,
        Set.ncard {e : H.edgeSet | o e = v} =
          Set.ncard {e : H.edgeSet | o e ≠ v ∧ v ∈ (e : Sym2 V)}

/-- G has an orientable 5-cycle double cover: five even subgraphs, with balanced orientations, that
cover every edge of G exactly twice and traverse each shared edge in opposite directions. -/
def HasOrientableFiveCycleDoubleCover {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (H : Fin 5 → G.Subgraph) (o : (i : Fin 5) → (H i).edgeSet → V),
    (∀ (i : Fin 5) (e : (H i).edgeSet), o i e ∈ (e : Sym2 V)) ∧
      (∀ (i : Fin 5) (v : V),
        Set.ncard {e : (H i).edgeSet | o i e = v} =
          Set.ncard {e : (H i).edgeSet | o i e ≠ v ∧ v ∈ (e : Sym2 V)}) ∧
        (∀ (i : Fin 5) (v : V), Even (Set.ncard {e : (H i).edgeSet | v ∈ (e : Sym2 V)})) ∧
          (∀ e : Sym2 V, e ∈ G.edgeSet →
            ∃ i j : Fin 5,
              i ≠ j ∧ e ∈ (H i).edgeSet ∧ e ∈ (H j).edgeSet ∧
                ∀ l : Fin 5, e ∈ (H l).edgeSet → l = i ∨ l = j) ∧
            ∀ (i j : Fin 5), i ≠ j →
              ∀ (e : Sym2 V) (hi : e ∈ (H i).edgeSet) (hj : e ∈ (H j).edgeSet),
                o i ⟨e, hi⟩ ≠ o j ⟨e, hj⟩

/-- Every finite bridgeless graph has an orientable 5-cycle double cover. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e) → HasOrientableFiveCycleDoubleCover G := by
  sorry

end OMA.S_orientable_five_cycle_double_cover
