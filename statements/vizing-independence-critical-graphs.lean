import Mathlib

/-!
# Vizing's independence number conjecture for edge-chromatic critical graphs

Source: https://arxiv.org/abs/1805.05996
Credit: @crapimge

A graph G with maximum degree Δ is Δ-critical if it is connected, has chromatic index Δ + 1
(class 2), and G - e is Δ-edge-colourable for every edge e. Conjecture (Vizing, Some unsolved
problems in graph theory, Uspekhi Mat. Nauk 23 (1968)): every Δ-critical graph on n vertices has
independence number at most n / 2. Known when n ≤ 2Δ (Luo and Zhao 2006) and for overfull graphs;
the best general bound is α(G) < 3n/5 (Woodall).

The statement below says: for every finite simple graph G with maximum degree Δ ≥ 1 that is
Δ-critical, every independent set of G has at most half of the vertices.

Conventions:
* A proper k-edge-colouring of G is a map from the edge set of G to Fin k that gives different
  colours to two distinct edges sharing an endpoint. The chromatic index of G is k when G has a
  proper k-edge-colouring and no proper j-edge-colouring for any j < k (this is the minimum, stated
  without needing a minimisation operator).
* Δ-critical means: G is connected, G.maxDegree = Δ, the chromatic index of G is Δ + 1, and for
  every edge e of G the graph G.deleteEdges {e} has a proper Δ-edge-colouring.
* The bound α(G) ≤ n / 2 is stated without introducing an independence number operator: every
  finite independent set s of G satisfies 2 * |s| ≤ |V|. This is equivalent to α(G) ≤ n / 2 for
  integer α(G) and n.
* No lower bound on Δ is imposed, matching the source: there are no 0-critical and no 1-critical
  graphs, so no degenerate case can violate the bound. Indeed the only connected graph of maximum
  degree 0 is the one-vertex graph, whose chromatic index is 0 and not Δ + 1 = 1, and the only
  connected graph of maximum degree 1 is K₂, whose chromatic index is 1 and not Δ + 1 = 2; both are
  therefore excluded by the definition. (Checked by brute force: the one-vertex graph and K₂ have
  chromatic index 0 and 1, and the small critical graphs K₃, C₅ have α = 1, 2 with 2 α ≤ n.)
-/

namespace OMA.S_vizing_independence_critical_graphs

/-- G has a proper k-edge-colouring: distinct edges sharing an endpoint get different colours. -/
def HasProperEdgeColouring {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.edgeSet → Fin k,
    ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
      (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → c e₁ ≠ c e₂

/-- The chromatic index of G is k: G has a proper k-edge-colouring and no proper j-edge-colouring
for j < k. -/
def ChromaticIndexEq {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  HasProperEdgeColouring G k ∧ ∀ j : ℕ, HasProperEdgeColouring G j → k ≤ j

/-- G is Δ-critical (Vizing): G is connected, has maximum degree Δ, has chromatic index Δ + 1, and
deleting any one of its edges leaves a graph with a proper Δ-edge-colouring. -/
def IsCritical {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) : Prop :=
  G.Connected ∧ G.maxDegree = Δ ∧ ChromaticIndexEq G (Δ + 1) ∧
    ∀ e : Sym2 V, e ∈ G.edgeSet → HasProperEdgeColouring (G.deleteEdges {e}) Δ

/-- Every Δ-critical graph on n vertices has independence number at most n / 2. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      IsCritical G Δ →
        ∀ s : Finset V, G.IsIndepSet (s : Set V) → 2 * s.card ≤ Fintype.card V := by
  sorry

end OMA.S_vizing_independence_critical_graphs
