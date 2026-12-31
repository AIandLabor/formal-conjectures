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
# A generalization of Vizing's theorem

by Moshe Rosenfeld

Let `H` be a simple `d`-uniform hypergraph, and assume that every set of `d - 1` points is contained in at most `r` edges. Then there exists an `(r + d - 1)`-edge-coloring so that any two edges which share `d - 1` vertices have distinct colors.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/a_generalization_of_vizings_theorem)
-/

@[expose] public section

namespace RosenfeldHypergraphEdgeColoring

/-- A simple `d`-uniform hypergraph is a finite family of `d`-element vertex sets. -/
def IsUniform {V : Type*} (d : ℕ) (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, e.card = d

/-- Every `(d - 1)`-set is contained in at most `r` edges. -/
def CodegreeAtMost {V : Type*} [DecidableEq V] (d r : ℕ) (H : Finset (Finset V)) : Prop :=
  ∀ s : Finset V, s.card = d - 1 → (H.filter fun e => s ⊆ e).card ≤ r

/-- An edge coloring in which edges sharing `d - 1` vertices get different colors. -/
def IsStrongEdgeColoring {V : Type*} [DecidableEq V] (d : ℕ) (H : Finset (Finset V)) {C : Type*} (c : Finset V → C) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → d - 1 ≤ (e ∩ f).card → c e ≠ c f

/--
**A generalization of Vizing's theorem.**

If a simple `d`-uniform hypergraph has every set of `d - 1` vertices contained in at most `r` edges, then its edges can be colored with `r + d - 1` colors so that any two edges sharing `d - 1` vertices have distinct colors.
-/ 
@[category research open, AMS 5]
theorem rosenfeld_hypergraph_edge_coloring :
    ∀ d r : ℕ, 2 ≤ d →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
        IsUniform d H → CodegreeAtMost d r H →
          ∃ c : Finset V → Fin (r + d - 1), IsStrongEdgeColoring d H c := by
  sorry

/-- A singleton family of a 2-set is 2-uniform. -/
@[category test, AMS 5]
theorem uniform_edge : IsUniform 2 ({{(0 : Fin 2), 1}} : Finset (Finset (Fin 2))) := by
  intro e he
  simp at he
  subst he
  decide

/-- Distinct colors are distinct. -/
@[category test, AMS 5]
theorem colors_pos (r d : ℕ) (hd : 2 ≤ d) : 0 < r + d - 1 := by
  omega

/-- The empty hypergraph is uniform. -/
@[category test, AMS 5]
theorem empty_uniform (V : Type*) [DecidableEq V] (d : ℕ) : IsUniform d (∅ : Finset (Finset V)) := by
  intro e he
  simp at he

end RosenfeldHypergraphEdgeColoring
