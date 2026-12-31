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
# Kourovka Problem 12.59

by A. A. Makhnëv

Does there exist a strongly regular graph with parameters $(85, 14, 3, 2)$ and a
non-connected neighbourhood of some vertex?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 12.59.
-/

@[expose] public section

namespace Kourovka.«12.59»

/-- The neighbourhood of `v`, as an induced subgraph. -/
def neighbourGraph {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph (G.neighborSet v) :=
  G.induce (G.neighborSet v)

/--
**Kourovka 12.59.**

Does there exist a strongly regular graph with parameters `(85, 14, 3, 2)` in which
the neighbourhood of some vertex is disconnected?
-/
@[category research open, question, AMS 5 20]
theorem kourovka_12_59 :
    ∃ (G : SimpleGraph (Fin 85)) (_ : DecidableRel G.Adj),
      G.IsSRGWith 85 14 3 2 ∧
      ∃ v : Fin 85, ¬ (neighbourGraph G v).Connected := by
  sorry

/-- The neighbour set of a vertex does not contain the vertex itself. -/
@[category test, AMS 5]
theorem not_mem_neighborSet_self {V : Type*} (G : SimpleGraph V) (v : V) :
    v ∉ G.neighborSet v := by
  simp

/-- A strongly regular graph with these parameters would have 85 vertices. -/
@[category test, AMS 5]
theorem card_fin_85 : Fintype.card (Fin 85) = 85 := by
  simp

/-- Adjacency is symmetric. -/
@[category test, AMS 5]
theorem adj_symm {V : Type*} (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : G.Adj v u :=
  h.symm

end Kourovka.«12.59»
