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
# Chromatic number of the `3/3`-power of a graph

The graph `G^(m/n)` is the `m`-power of the `n`-subdivision of `G`.

Conjecture: if `Δ(G) ≥ 2`, then `χ(G^(3/3)) ≤ 2 Δ(G) + 1`.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/chromatic_number_of_frac_3_3_power_of_graph).
-/

@[expose] public section

namespace ChromaticNumberThreeThirdsPower

/-- Vertices of the 3-subdivision: original vertices, plus two subdivision vertices on each edge. -/
abbrev SubdivVertex {V : Type*} (G : SimpleGraph V) :=
  V ⊕ (G.edgeSet × Fin 2)

/-- The subdivision vertex on edge `e` with index `i`. -/
def subdiv {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) (i : Fin 2) : SubdivVertex G :=
  Sum.inr (e, i)

/-- Adjacency in the 3-subdivision.
An original vertex is adjacent to the subdivision vertex next to it on an incident edge.
The two subdivision vertices of one edge are adjacent. -/
def subdivAdj {V : Type*} (G : SimpleGraph V) : SubdivVertex G → SubdivVertex G → Prop
  | Sum.inl v, Sum.inr (e, i) =>
      v ∈ (e : Sym2 V) ∧ ((i = 0 ∧ v = (e : Sym2 V).out.1) ∨ (i = 1 ∧ v = (e : Sym2 V).out.2))
  | Sum.inr (e, i), Sum.inl v =>
      v ∈ (e : Sym2 V) ∧ ((i = 0 ∧ v = (e : Sym2 V).out.1) ∨ (i = 1 ∧ v = (e : Sym2 V).out.2))
  | Sum.inr (e, i), Sum.inr (f, j) =>
      e = f ∧ i ≠ j
  | _, _ => False

/-- The 3-subdivision of `G`. -/
def threeSubdivision {V : Type*} (G : SimpleGraph V) : SimpleGraph (SubdivVertex G) :=
  SimpleGraph.fromRel (subdivAdj G)

/-- The `3/3`-power: vertices at distance at most 3 in the 3-subdivision. -/
def threeThirdsPower {V : Type*} (G : SimpleGraph V) : SimpleGraph (SubdivVertex G) :=
  SimpleGraph.fromRel fun a b => (threeSubdivision G).edist a b ≤ 3

/--
**Chromatic number of the `3/3`-power.**

If `G` is a finite graph with maximum degree at least 2, then the `3/3`-power of `G`
has chromatic number at most `2 Δ(G) + 1`.
-/
@[category research open, AMS 5]
theorem chromatic_number_three_thirds_power
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 2 ≤ G.maxDegree) :
    (threeThirdsPower G).chromaticNumber ≤ 2 * G.maxDegree + 1 := by
  sorry

/-- The two subdivision vertices of one edge are distinct. -/
@[category test, AMS 5]
theorem fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by
  decide

/-- Maximum degree is nonnegative. -/
@[category test, AMS 5]
theorem maxDegree_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.maxDegree :=
  Nat.zero_le _

/-- A graph with maximum degree at least 2 has maximum degree at least 1. -/
@[category test, AMS 5]
theorem one_le_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2 ≤ G.maxDegree) : 1 ≤ G.maxDegree :=
  le_trans (by decide) h

end ChromaticNumberThreeThirdsPower
