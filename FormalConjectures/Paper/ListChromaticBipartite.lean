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
# List chromatic number and maximum degree of bipartite graphs

by Noga Alon

There is a constant `c` such that the list chromatic number of any bipartite graph of maximum degree `Δ` is at most `c log Δ`.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/list_chromatic_number_and_maximum_degree_of_bipartite_graphs)
-/

@[expose] public section

open SimpleGraph

namespace ListChromaticBipartite

/--
**List chromatic number and maximum degree of bipartite graphs.**

There is a constant `c` such that every finite bipartite graph `G` of maximum degree `Δ ≥ 2` satisfies `χ_L(G) ≤ c log Δ`.
-/ 
@[category research open, AMS 5]
theorem list_chromatic_bipartite :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Colorable 2 → 2 ≤ G.maxDegree →
          (G.listChromaticNumber : ℝ) ≤ c * Real.log (G.maxDegree : ℝ) := by
  sorry

/-- The empty graph on two vertices is bipartite. -/
@[category test, AMS 5]
theorem bot_bipartite : (⊥ : SimpleGraph (Fin 2)).Colorable 2 := by
  refine ⟨⟨fun v => v, ?_⟩⟩
  intro u v h
  exact h.elim

/-- The logarithm is positive for maximum degree at least 2. -/
@[category test, AMS 5]
theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- A positive constant can absorb the logarithm base. -/
@[category test, AMS 5]
theorem log_mono_example : Real.log 2 ≤ Real.log 3 := by
  exact Real.log_le_log (by norm_num) (by norm_num)

end ListChromaticBipartite
