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
# Sabidussi's Eulerian decomposition conjecture

Let `G` be an Eulerian graph of minimum degree `4`, and let `W` be an Eulerian tour of `G`.
Then `G` admits a decomposition into cycles none of which contains two consecutive edges of `W`.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_prescirbed_eulerian_tour)
-/

@[expose] public section

open SimpleGraph

namespace SabidussiEulerianDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A closed trail that traverses every edge exactly once. -/
def IsEulerianTour {G : SimpleGraph V} {u : V} (W : G.Walk u u) : Prop :=
  W.IsTrail ∧ ∀ e ∈ G.edgeSet, e ∈ W.edges

/-- Two edges are consecutive on the closed tour `W`, including the pair formed by its last and first edges. -/
def ConsecutiveOnTour {G : SimpleGraph V} {u : V} (W : G.Walk u u) (e f : Sym2 V) : Prop :=
  e ≠ f ∧
    ((∃ i j : ℕ, i < W.edges.length ∧ j < W.edges.length ∧
        W.edges[i]? = some e ∧ W.edges[j]? = some f ∧
        (j = i + 1 ∨ (i + 1 = W.edges.length ∧ j = 0))) ∨
     (∃ i j : ℕ, i < W.edges.length ∧ j < W.edges.length ∧
        W.edges[i]? = some f ∧ W.edges[j]? = some e ∧
        (j = i + 1 ∨ (i + 1 = W.edges.length ∧ j = 0))))

/-- The cycles in `cycles` decompose `G`: their edge sets are pairwise disjoint and cover every edge of `G`. -/
def IsCycleDecomposition (G : SimpleGraph V) [DecidableRel G.Adj]
    (cycles : Finset (Σ v : V, G.Walk v v)) : Prop :=
  (∀ c ∈ cycles, c.2.IsCycle) ∧
  (∀ e ∈ G.edgeFinset, ∃! c, c ∈ cycles ∧ e ∈ c.2.edges) 

/-- No cycle of the decomposition contains two edges that are consecutive on `W`. -/
def AvoidsConsecutive {G : SimpleGraph V} {u : V} (W : G.Walk u u)
    (cycles : Finset (Σ v : V, G.Walk v v)) : Prop :=
  ∀ c ∈ cycles, ∀ e ∈ c.2.edges, ∀ f ∈ c.2.edges, ¬ ConsecutiveOnTour W e f

/--
**Sabidussi's Eulerian decomposition conjecture.**

If `G` is Eulerian of minimum degree at least `4` and `W` is an Eulerian tour of `G`, then the edges of `G` can be decomposed into cycles, none of which contains two consecutive edges of `W`.
-/ 
@[category research open, AMS 5]
theorem sabidussi_eulerian_decomposition :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected →
      (∀ v, Even (G.degree v)) →
      4 ≤ G.minDegree →
      ∀ (u : V) (W : G.Walk u u), IsEulerianTour W →
        ∃ cycles : Finset (Σ v : V, G.Walk v v),
          IsCycleDecomposition G cycles ∧ AvoidsConsecutive W cycles := by
  sorry

/-- The cycle graph `C₄` is connected. -/
@[category test, AMS 5]
theorem c4_connected : (cycleGraph 4).Connected := by
  decide

/-- Every vertex of `C₄` has even degree. -/
@[category test, AMS 5]
theorem c4_even_degree : ∀ v : Fin 4, Even ((cycleGraph 4).degree v) := by
  decide

/-- `C₄` has minimum degree 2, so it is below the degree hypothesis. -/
@[category test, AMS 5]
theorem c4_minDegree : (cycleGraph 4).minDegree = 2 := by
  decide

end SabidussiEulerianDecomposition
