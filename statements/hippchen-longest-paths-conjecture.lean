import Mathlib

/-!
# Hippchen's conjecture: two longest paths in a k-connected graph share k vertices

Source: https://arxiv.org/abs/2011.09061
Credit: @crapimge

Conjecture (T. Hippchen, Intersections of longest paths and cycles, M.S. thesis, Georgia State
University, 2008): if G is a k-connected graph, then any two longest paths of G have at least k
vertices in common. The complete bipartite graph K_{k,2k+2} shows that this would be tight. It is
proved for k <= 3 (Hippchen), for k = 4 (Gutierrez, arXiv:2008.02163), for k = 5 and for
k >= (n+2)/5 (Cho, Choi and Park, arXiv:2011.09061), for k = 6 and for k >= (n+22)/9
(arXiv:2611.07145); the best general bound is floor(k/600) (arXiv:2609.20724, 2026), which describes
the conjecture as open in general.

The statement below asserts the conjecture: for a k-connected graph G with k >= 1, the vertex sets of
any two longest paths of G have at least k common vertices.

Conventions:
* A graph is k-vertex-connected when it has more than k vertices and deleting any set of fewer than k
  vertices leaves a connected graph. Mathlib has no notion of k-connectivity, so it is defined here.
  The size condition k + 1 <= |V| is the one from the standard definition, and it is almost redundant
  for this statement: because Mathlib's Connected demands a nonempty vertex set, the only graphs with
  |V| = k satisfying the deletion condition are the complete graphs K_k (verified for k = 2, 3, 4, 5),
  whose longest cycles are Hamiltonian and hence meet the conclusion, while graphs with |V| < k fail
  the deletion condition outright. Keeping the condition makes the hypothesis exactly the usual one.
* A path is a walk with Walk.IsPath, and its vertices are the support of the walk. The statement
  speaks about vertex SETS of paths, so that two longest paths with different endpoints can be
  compared; a path is longest when no path has more vertices.
* The conclusion is k <= |s1 ∩ s2|, i.e. the two longest paths have at least k common vertices.
* Checked on small graphs by enumerating all longest paths: K5, the Petersen graph (its longest paths
  are Hamiltonian, so the bound holds trivially there) and the tight example K_{2,6}, whose longest
  paths have 5 vertices and two of which share exactly 2 = k vertices.
* The source states the conjecture for k-connected graphs without a lower bound on k; here k >= 1 is
  assumed, which is the non-degenerate case (for k = 1 the assertion is that any two longest paths in
  a connected graph meet, which is the classical fact behind the conjecture). The graph is finite.
-/

namespace OMA.S_hippchen_longest_paths_conjecture

/-- G is k-vertex-connected: it has more than k vertices, and deleting any set of fewer than k
vertices leaves a connected graph. -/
def IsKConnected {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k + 1 ≤ Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce {v : V | v ∉ S}).Connected

/-- s is the vertex set of a path of G. -/
def IsPathVertexSet {V : Type} [DecidableEq V] (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ P.support.toFinset = s

/-- s is the vertex set of a longest path of G. -/
def IsLongestPathVertexSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s : Finset V) : Prop :=
  IsPathVertexSet G s ∧ ∀ t : Finset V, IsPathVertexSet G t → t.card ≤ s.card

/-- Hippchen's conjecture: in a k-connected graph, any two longest paths have at least k vertices in
common. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (s₁ s₂ : Finset V),
      1 ≤ k →
        IsKConnected G k →
          IsLongestPathVertexSet G s₁ →
            IsLongestPathVertexSet G s₂ → k ≤ (s₁ ∩ s₂).card := by
  sorry

end OMA.S_hippchen_longest_paths_conjecture
