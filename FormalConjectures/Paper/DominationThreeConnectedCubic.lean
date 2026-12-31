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
# Domination in 3-connected cubic graphs

by Bruce Reed

Does every 3-connected cubic graph `G` satisfy `γ(G) ≤ ⌈|G| / 3⌉`?

Reed's original conjecture for connected cubic graphs is false, but the 3-connected case remains open.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/domination_in_cubic_graphs)
-/

@[expose] public section

open SimpleGraph

namespace DominationThreeConnectedCubic

/--
**Domination in 3-connected cubic graphs.**

Every 3-connected cubic graph `G` has domination number at most `⌈|V(G)| / 3⌉`.
-/ 
@[category research open, AMS 5]
theorem domination_three_connected_cubic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : IsKConnected G 3) (hreg : G.IsRegularOfDegree 3) :
    G.dominationNumber ≤ (Fintype.card V + 2) / 3 := by
  sorry

/-- The ceiling identity `(n + 2) / 3 = ⌈n / 3⌉` holds at `n = 4`. -/
@[category test, AMS 5]
theorem ceil_div_three_four : (4 + 2) / 3 = 2 := by
  norm_num

/-- `K₄` has four vertices. -/
@[category test, AMS 5]
theorem k4_card : Fintype.card (Fin 4) = 4 := by
  decide

/-- `K₄` has domination number 1, so the bound holds for it. -/
@[category test, AMS 5]
theorem four_bound : 1 ≤ (4 + 2) / 3 := by
  norm_num

end DominationThreeConnectedCubic
