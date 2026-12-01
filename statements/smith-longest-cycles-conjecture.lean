import Mathlib

/-!
# Smith's conjecture: two longest cycles in a k-connected graph share k vertices

Source: https://arxiv.org/abs/2609.20724
Credit: @crapimge

Conjecture (S. Smith; recorded by M. Groetschel, On intersections of longest cycles, in Graph Theory
and Combinatorics, Academic Press 1984): for every k >= 2, any two longest cycles of a k-connected
graph have at least k vertices in common. The complete bipartite graph K_{k,n-k} with n >= 3k shows
that the bound is sharp. It is known for 2 <= k <= 8 and for dense ranges such as n <= 9k - 30
(arXiv:2611.07145); the best general lower bounds are of order k^{8/11} (Chen, arXiv:2608.30353) and
k/600 (arXiv:2609.20724, 2026), which describes the conjecture as open.

The statement below asserts the conjecture: for k >= 2 and a k-connected graph G, the vertex sets of
any two longest cycles of G have at least k common vertices.

Conventions:
* A graph is k-vertex-connected when it has more than k vertices and deleting any set of fewer than k
  vertices leaves a connected graph. Mathlib has no notion of k-connectivity, so it is defined here.
  The size condition k + 1 <= |V| is the one from the standard definition, and it is almost redundant
  for this statement: because Mathlib's Connected demands a nonempty vertex set, the only graphs with
  |V| = k satisfying the deletion condition are the complete graphs K_k (verified for k = 2, 3, 4, 5),
  whose longest cycles are Hamiltonian and hence meet the conclusion, while graphs with |V| < k fail
  the deletion condition outright. Keeping the condition makes the hypothesis exactly the usual one.
* A cycle is a closed walk with Walk.IsCycle, and its vertices are the support of the walk. The
  statement speaks about vertex SETS of cycles rather than about walks, so that two longest cycles
  with different starting points can be compared; a cycle is longest when no cycle has more vertices.
* The conclusion is k <= |s1 ∩ s2|, i.e. the two longest cycles have at least k common vertices.
* The graph is finite (Fintype) because the conjecture is about finite graphs.
* Checked on small graphs by enumerating all longest cycles: K4, K5, K6, C5, the Petersen graph (ten
  longest cycles of size 9, any two of them sharing at least 8 vertices, both as a 3-connected and as
  a 2-connected graph) and the sharp examples K_{2,4} (two longest 4-cycles sharing exactly 2 = k
  vertices) and K_{3,5} (longest cycles of size 6, minimum pairwise intersection 4).
-/

namespace OMA.S_smith_longest_cycles_conjecture

/-- G is k-vertex-connected: it has more than k vertices, and deleting any set of fewer than k
vertices leaves a connected graph. -/
def IsKConnected {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k + 1 ≤ Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce {v : V | v ∉ S}).Connected

/-- s is the vertex set of a cycle of G. -/
def IsCycleVertexSet {V : Type} [DecidableEq V] (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∃ (v : V) (C : G.Walk v v), C.IsCycle ∧ C.support.toFinset = s

/-- s is the vertex set of a longest cycle of G. -/
def IsLongestCycleVertexSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s : Finset V) : Prop :=
  IsCycleVertexSet G s ∧ ∀ t : Finset V, IsCycleVertexSet G t → t.card ≤ s.card

/-- Smith's conjecture: in a k-connected graph with k >= 2, any two longest cycles have at least k
vertices in common. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (s₁ s₂ : Finset V),
      2 ≤ k →
        IsKConnected G k →
          IsLongestCycleVertexSet G s₁ →
            IsLongestCycleVertexSet G s₂ → k ≤ (s₁ ∩ s₂).card := by
  sorry

end OMA.S_smith_longest_cycles_conjecture
