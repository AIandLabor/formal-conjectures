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
# Forcing a K6-minor

by Janos Barat, Gwenael Joret and David R. Wood

Every graph with minimum degree at least 7 contains a K6-minor.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/forcing_a_k_6_minor)
-/

@[expose] public section

open SimpleGraph

namespace ForcingK6Minor

variable {V W : Type*}

/-- `B` is a model of `H` in `G`: branch sets are connected, pairwise disjoint,
and adjacent vertices of `H` are joined by an edge between their branch sets. -/
structure IsMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W -> Set V) : Prop where
  connected : forall w, (G.induce (B w)).Connected
  disjoint : Pairwise fun u v => Disjoint (B u) (B v)
  adj : forall ⦃u v⦄, H.Adj u v -> exists x, x ∈ B u ∧ exists y, y ∈ B v ∧ G.Adj x y

/-- `H` is a minor of `G`. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  exists B : W -> Set V, IsMinorModel H G B

/--
**Forcing a K6-minor.**

Every finite graph with minimum degree at least 7 contains a K6-minor.
-/
@[category research open, AMS 5]
theorem forcing_k6_minor :
    forall (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      7 <= G.minDegree -> IsMinor (completeGraph (Fin 6)) G := by
  sorry

/-- A graph is a minor of itself. -/
@[category test, AMS 5]
theorem isMinor_refl (G : SimpleGraph V) : IsMinor G G := by
  refine ⟨fun v => {v}, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro w
    exact SimpleGraph.Connected.of_subsingleton
  · intro u v huv
    exact Set.disjoint_singleton.2 huv
  · intro u v huv
    exact ⟨u, rfl, v, rfl, huv⟩

/-- The complete graph on six vertices has a K6-minor. -/
@[category test, AMS 5]
theorem k6_minor_self : IsMinor (completeGraph (Fin 6)) (completeGraph (Fin 6)) :=
  isMinor_refl _

/-- Seven is positive. -/
@[category test, AMS 5]
theorem seven_pos : 0 < (7 : Nat) := by
  decide

end ForcingK6Minor
