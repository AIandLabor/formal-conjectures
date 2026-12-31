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
# Forcing a 2-regular minor

by Bruce Reed and David R. Wood

Every graph with average degree at least (4/3)t - 2 contains every 2-regular graph on t vertices as a minor.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/forcing_a_2_regular_minor)
-/

@[expose] public section

open SimpleGraph

namespace ForcingTwoRegularMinor

variable {V W : Type*}

/-- A minor model assigns connected, pairwise disjoint branch sets, with an edge between branch sets of adjacent vertices. -/
structure IsMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W -> Set V) : Prop where
  connected : forall w, (G.induce (B w)).Connected
  disjoint : Pairwise fun u v => Disjoint (B u) (B v)
  adj : forall ⦃u v⦄, H.Adj u v -> exists x, x ∈ B u ∧ exists y, y ∈ B v ∧ G.Adj x y

/-- `H` is a minor of `G`. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  exists B : W -> Set V, IsMinorModel H G B

/--
**Forcing a 2-regular minor.**

For `t ≥ 3`, every finite graph whose average degree is at least `(4/3)t - 2` contains every 2-regular graph on `t` vertices as a minor.
-/
@[category research open, AMS 5]
theorem forcing_two_regular_minor :
    forall t : Nat, 3 <= t ->
      forall (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        ((4 : Real) / 3) * t - 2 <= (2 * G.edgeFinset.card : Real) / Fintype.card V ->
          forall (H : SimpleGraph (Fin t)) [DecidableRel H.Adj], H.IsRegularOfDegree 2 -> IsMinor H G := by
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

/-- The hypothesis `t ≥ 3` includes the smallest 2-regular order. -/
@[category test, AMS 5]
theorem three_le_three : 3 <= 3 := le_rfl

/-- The threshold is positive for `t = 3`. -/
@[category test, AMS 5]
theorem threshold_three : (0 : Real) < ((4 : Real) / 3) * 3 - 2 := by
  norm_num

end ForcingTwoRegularMinor
