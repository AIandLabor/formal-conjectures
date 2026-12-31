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
# Hoffmann-Ostenhof's 3-edge-coloring conjecture

Suppose $G$ is a connected cubic graph with more than two vertices that admits a 3-edge-coloring.
Then there is an edge $e$ such that the cubic graph homeomorphic to $G - e$ has a 3-edge-coloring.

The page records the equivalent nowhere-zero 4-flow form: if a cubic graph has a nowhere-zero 4-flow,
then some edge $e$ can be deleted so that $G - e$ still has a nowhere-zero 4-flow.
Suppressing the two degree-2 vertices of $G - e$ does not change whether a nowhere-zero 4-flow exists.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/3_edge_coloring_conjecture)
-/

@[expose] public section

open SimpleGraph

namespace HoffmannOstenhof

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An oriented nowhere-zero $\mathbb{Z}/4\mathbb{Z}$-flow, equivalent to a nowhere-zero 4-flow. -/
def HasNowhereZeroFourFlow (G : SimpleGraph V) : Prop :=
  ∃ f : V → V → ZMod 4,
    (∀ u v, f u v = - f v u) ∧
    (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
    (∀ u v, G.Adj u v → f u v ≠ 0) ∧
    (∀ u, ∑ v, f u v = 0)

/-- Delete one undirected edge. -/
def deleteEdge (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ≠ e
  symm := ⟨fun u v h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

/--
**Hoffmann-Ostenhof conjecture.**

If a connected cubic graph on more than two vertices has a nowhere-zero 4-flow, then some edge can be
removed and the remaining graph still has a nowhere-zero 4-flow.
-/
@[category research open, AMS 5]
theorem hoffmann_ostenhof_three_edge_coloring :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected →
      G.IsRegularOfDegree 3 →
      2 < Fintype.card V →
      HasNowhereZeroFourFlow G →
        ∃ e ∈ G.edgeFinset, HasNowhereZeroFourFlow (deleteEdge G e) := by
  sorry

/-- The zero function is antisymmetric. -/
@[category test, AMS 5]
theorem zero_antisymm (_u _v : Fin 3) : (0 : ZMod 4) = - (0 : ZMod 4) := by
  simp

/-- $K_4$ is cubic. -/
@[category test, AMS 5]
theorem k4_cubic : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by
  decide

/-- $K_4$ has four vertices. -/
@[category test, AMS 5]
theorem k4_card : 2 < Fintype.card (Fin 4) := by
  decide

end HoffmannOstenhof
