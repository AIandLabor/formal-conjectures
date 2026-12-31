/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Minimal graphs with a prescribed number of spanning trees

Let $n \ge 3$ and let $\alpha(n)$ be the least integer $k$ such that some simple graph
on $k$ vertices has exactly $n$ spanning trees. Sedláček asked for the asymptotic
behaviour of $\alpha$. The conjecture is $\alpha(n) = o(\log n)$.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/minimal_graphs_with_a_prescribed_number_of_spanning_trees)
* J. Sedláček, On the minimal graph with a given number of spanning trees, Canad. Math. Bull. 13 (1970), 515–517.
-/

@[expose] public section

open SimpleGraph

namespace MinimalGraphsPrescribedSpanningTrees

/-- The number of spanning trees of a finite graph: spanning subgraphs that are trees. -/
noncomputable def spanningTreeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Set.ncard {T : SimpleGraph V | T ≤ G ∧ T.IsTree}

/-- Some simple graph on $k$ vertices has exactly $n$ spanning trees. -/
def HasGraphWithSpanningTrees (k n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin k), spanningTreeCount G = n

/-- $\alpha(n)$ is the least number of vertices of a simple graph with exactly $n$ spanning trees. -/
noncomputable def alpha (n : ℕ) : ℕ :=
  sInf {k : ℕ | HasGraphWithSpanningTrees k n}

/--
**Minimal graphs with a prescribed number of spanning trees.**

$\alpha(n) = o(\log n)$: for every $\varepsilon > 0$, $\alpha(n) \le \varepsilon \log n$
for all sufficiently large $n$.
-/
@[category research open, AMS 5]
theorem minimal_graphs_prescribed_spanning_trees :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (alpha n : ℝ) ≤ ε * Real.log n := by
  sorry

/-- A spanning tree of a tree is the tree itself. -/
@[category test, AMS 5]
theorem spanningTree_of_tree_eq {V : Type*} [Fintype V] {G T : SimpleGraph V}
    (hG : G.IsTree) (hT : T.IsTree) (hle : T ≤ G) : T = G := by
  classical
  have hcardT : T.edgeSet.ncard + 1 = Nat.card V := hT.ncard_edgeSet_add_one
  have hcardG : G.edgeSet.ncard + 1 = Nat.card V := hG.ncard_edgeSet_add_one
  have hEq : T.edgeSet.ncard = G.edgeSet.ncard := by omega
  have hsub : T.edgeSet ⊆ G.edgeSet := edgeSet_mono hle
  have hfin : G.edgeSet.Finite := Set.toFinite _
  have hedges : T.edgeSet = G.edgeSet :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) hfin
  exact SimpleGraph.edgeSet_injective hedges

/-- A tree has exactly one spanning tree. -/
@[category test, AMS 5]
theorem spanningTreeCount_of_tree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) : spanningTreeCount G = 1 := by
  have hset : {T : SimpleGraph V | T ≤ G ∧ T.IsTree} = {G} := by
    ext T
    constructor
    · intro hT
      exact spanningTree_of_tree_eq hG hT.2 hT.1
    · intro h
      simp only [Set.mem_singleton_iff] at h
      subst h
      exact ⟨le_rfl, hG⟩
  simp [spanningTreeCount, hset]

/-- The one-vertex graph is a tree, hence has one spanning tree. -/
@[category test, AMS 5]
theorem spanningTreeCount_fin_one :
    spanningTreeCount (⊤ : SimpleGraph (Fin 1)) = 1 := by
  apply spanningTreeCount_of_tree
  exact IsTree.of_subsingleton

/-- A graph with no edges and two vertices is not a tree. -/
@[category test, AMS 5]
theorem bot_fin_two_not_tree : ¬ (⊥ : SimpleGraph (Fin 2)).IsTree := by
  intro h
  have := h.connected
  have h01 : (⊥ : SimpleGraph (Fin 2)).Reachable 0 1 := this 0 1
  rw [SimpleGraph.reachable_bot] at h01
  exact absurd h01 (by decide)

end MinimalGraphsPrescribedSpanningTrees
