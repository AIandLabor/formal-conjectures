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
# List colorings of edge-critical graphs

by Bojan Mohar

Suppose `G` is a `Δ`-edge-critical graph. Suppose that for each edge `e` of `G`, there is a list `L(e)` of `Δ` colors. Then `G` is `L`-edge-colorable unless all lists are equal to each other.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/list_colorings_of_edge_critical_graphs)
-/

@[expose] public section

open SimpleGraph

namespace ListEdgeCritical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A proper edge coloring from lists: adjacent edges get different colors, and each edge uses a color from its list. -/
def IsListEdgeColoring (G : SimpleGraph V) [DecidableRel G.Adj] (L : Sym2 V → Finset ℕ)
    (c : Sym2 V → ℕ) : Prop :=
  (∀ e ∈ G.edgeFinset, c e ∈ L e) ∧
    ∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, e ≠ f →
      (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f

/-- `G` is `k`-edge-colorable. -/
def EdgeColorable (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∃ c : Sym2 V → ℕ, (∀ e ∈ G.edgeFinset, c e < k) ∧
    ∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, e ≠ f →
      (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f

/-- The graph obtained by deleting the edge `e`. -/
def deleteEdge (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ≠ e
  symm := ⟨fun u v h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

/-- `G` is `Δ`-edge-critical: it is not `Δ`-edge-colorable, but deleting any edge makes it `Δ`-edge-colorable. -/
def IsDeltaEdgeCritical (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ¬ EdgeColorable G G.maxDegree ∧
    ∀ e ∈ G.edgeFinset,
      letI : DecidableRel (deleteEdge G e).Adj := fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ s(u, v) ≠ e))
      EdgeColorable (deleteEdge G e) G.maxDegree

/--
**List colorings of edge-critical graphs.**

If `G` is `Δ`-edge-critical and every edge is assigned a list of `Δ` colors, then `G` has a proper edge coloring from those lists unless all the lists are equal.
-/ 
@[category research open, AMS 5]
theorem list_edge_critical :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (L : Sym2 V → Finset ℕ),
      IsDeltaEdgeCritical G →
      (∀ e ∈ G.edgeFinset, (L e).card = G.maxDegree) →
      (∃ e ∈ G.edgeFinset, ∃ f ∈ G.edgeFinset, L e ≠ L f) →
        ∃ c : Sym2 V → ℕ, IsListEdgeColoring G L c := by
  sorry

/-- An empty list assignment is not a `Δ`-list assignment when `Δ` is positive. -/
@[category test, AMS 5]
theorem empty_list_card : (∅ : Finset ℕ).card = 0 := rfl

/-- The complete graph `K₃` has maximum degree 2. -/
@[category test, AMS 5]
theorem k3_maxDegree : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by
  decide

/-- Two different lists are different. -/
@[category test, AMS 5]
theorem lists_differ : ({0, 1} : Finset ℕ) ≠ {0, 2} := by
  decide

end ListEdgeCritical
