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
# Ascending subgraph decomposition

An ascending subgraph decomposition of a graph $G$ with $\binom{m+1}{2}$ edges is a partition of
the edges of $G$ into subgraphs $H_1,\ldots,H_m$ such that $H_i$ has $i$ edges and $H_i$ is
isomorphic to a subgraph of $H_{i+1}$.

Alavi, Boals, Chartrand, Erdős and Oellermann conjectured that every graph with
$\binom{m+1}{2}$ edges has an ascending subgraph decomposition. The conjecture is known for
forests and for regular graphs, and Katsamaktsis, Letzter, Pokrovskiy and Sudakov proved it
for all sufficiently large $m$. The statement for every $m$ remains open.

*References:*
* [ABC E O87] Y. Alavi, A. J. Boals, G. Chartrand, P. Erdős and O. R. Oellermann, The ascending
  subgraph decomposition problem, *Congressus Numerantium* 58 (1987), 7--14.
* [KLPS25] K. Katsamaktsis, S. Letzter, A. Pokrovskiy and B. Sudakov, Ascending subgraph
  decomposition, *Journal of Combinatorial Theory, Series B* 173 (2025), 14--44.
-/

@[expose] public section

open SimpleGraph

namespace AscendingSubgraphDecomposition

/-- The graphs $H_i$ partition the edges of $G$. -/
def IsEdgeDecomposition {V : Type*} {m : ℕ} (G : SimpleGraph V) (H : Fin m → SimpleGraph V) :
    Prop :=
  (∀ i, H i ≤ G) ∧
    (∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (H i).edgeSet

/-- $G$ has an ascending subgraph decomposition: its edges split into $m$ subgraphs, the
$i$-th having $i+1$ edges, and each is isomorphic to a subgraph of the next. -/
def HasAscendingSubgraphDecomposition {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    Prop :=
  ∃ H : Fin m → SimpleGraph V,
    IsEdgeDecomposition G H ∧
      (∀ i : Fin m, (H i).edgeSet.ncard = i.1 + 1) ∧
        ∀ i : Fin m, ∀ h : i.1 + 1 < m, H i ⊑ H ⟨i.1 + 1, h⟩

/--
**Ascending subgraph decomposition conjecture.**

Does every finite graph with $\binom{m+1}{2}$ edges have an ascending subgraph decomposition?
-/
@[category research open, question, AMS 5]
theorem ascending_subgraph_decomposition :
    ∀ (m n : ℕ) (G : SimpleGraph (Fin n)),
      G.edgeSet.ncard = (m + 1).choose 2 →
        HasAscendingSubgraphDecomposition G m := by
  sorry

/-- The empty graph is an edge decomposition of itself into no pieces. -/
@[category test, AMS 5]
theorem empty_decomposition (n : ℕ) :
    IsEdgeDecomposition (⊥ : SimpleGraph (Fin n)) (fun i : Fin 0 => nomatch i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact nomatch i
  · intro i
    exact nomatch i
  · intro e he
    simp at he

/-- A graph with one edge is an edge decomposition of itself into one piece. -/
@[category test, AMS 5]
theorem singleton_decomposition {V : Type*} (G : SimpleGraph V) :
    IsEdgeDecomposition G (fun _ : Fin 1 => G) := by
  refine ⟨fun _ => le_rfl, ?_, ?_⟩
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · intro e he
    exact ⟨0, he⟩

/-- Every graph is contained in itself. -/
@[category test, AMS 5]
theorem contained_self {V : Type*} (G : SimpleGraph V) : G ⊑ G :=
  ⟨Copy.id G⟩

/-- The empty graph has no edges. -/
@[category test, AMS 5]
theorem bot_edgeSet_ncard (n : ℕ) : (⊥ : SimpleGraph (Fin n)).edgeSet.ncard = 0 := by
  simp

end AscendingSubgraphDecomposition
