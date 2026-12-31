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
# Are critical k-forests tight?

by Ricardo Strausz

Let `H` be a `k`-uniform hypergraph. If `H` is a critical `k`-forest, then it is a `k`-tree.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/are_critical_k_forests_tight)
-/

@[expose] public section

namespace CriticalKForests

/-- A `k`-uniform hypergraph on `V`. -/
def IsUniform {V : Type*} (k : ℕ) (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, e.card = k

/-- The coloring `c` makes the edge `e` rainbow. -/
def Rainbow {V : Type*} {C : Type*} [DecidableEq C] (c : V → C) (e : Finset V) : Prop :=
  (e.image c).card = e.card

/-- A `k`-forest: for every edge there is a `k`-coloring in which that edge is the only rainbow edge. -/
def IsKForest {V : Type*} [DecidableEq V] (k : ℕ) (H : Finset (Finset V)) : Prop :=
  IsUniform k H ∧
    ∀ e ∈ H, ∃ c : V → Fin k, Rainbow c e ∧ ∀ f ∈ H, Rainbow c f → f = e

/-- Every coloring with `c` colors has a rainbow edge. -/
def ForcesRainbow {V : Type*} [DecidableEq V] (_k c : ℕ) (H : Finset (Finset V)) : Prop :=
  ∀ col : V → Fin c, ∃ e ∈ H, Rainbow col e

/-- A `k`-graph is tight when its heterochromatic number equals `k`. -/
def IsTight {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (H : Finset (Finset V)) : Prop :=
  ForcesRainbow k k H ∧ ∀ c : ℕ, c < k → ¬ ForcesRainbow k c H

/-- A critical `k`-forest is a `k`-forest to which no missing `k`-edge can be added. -/
def IsCritical {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (H : Finset (Finset V)) : Prop :=
  IsKForest k H ∧
    ∀ e : Finset V, e.card = k → e ∉ H → ¬ IsKForest k (insert e H)

/--
**Are critical k-forests tight?**

Every critical `k`-forest is tight, hence a `k`-tree.
-/ 
@[category research open, AMS 5]
theorem critical_k_forests_tight :
    ∀ k : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
        IsCritical k H → IsTight k H := by
  sorry

/-- The empty hypergraph is uniform. -/
@[category test, AMS 5]
theorem empty_uniform (V : Type*) (k : ℕ) : IsUniform k (∅ : Finset (Finset V)) := by
  intro e he
  simp at he

/-- Uniformity is preserved by the empty hypergraph on one vertex. -/
@[category test, AMS 5]
theorem empty_uniform_two : IsUniform 2 (∅ : Finset (Finset (Fin 1))) := empty_uniform (Fin 1) 2

/-- A 2-uniform edge has two vertices. -/
@[category test, AMS 5]
theorem pair_card : ({0, 1} : Finset (Fin 2)).card = 2 := by
  decide

end CriticalKForests
