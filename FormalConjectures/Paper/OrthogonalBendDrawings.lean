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
# 3D minimum-bend orthogonal graph drawings

A 3D orthogonal point-drawing places vertices at distinct points of the cubic lattice and
routes each edge along a lattice path. A bend is a change of direction along that path.

The question is whether every simple graph of maximum degree at most 6 has such a drawing
with at most two bends on every edge.

*References:*
* [TOPP 46](https://topp.openproblem.net/p46), 3D Minimum-Bend Orthogonal Graph Drawings.
* D. R. Wood, Optimal three-dimensional orthogonal graph drawing in the general position model,
  Theoret. Comput. Sci. 299 (2003).
*-/

@[expose] public section

namespace OrthogonalBendDrawings

abbrev Grid := Fin 3 → ℤ

/-- Axis-parallel unit step. -/
def IsUnitStep (p q : Grid) : Prop :=
  ∃ i : Fin 3, (q i = p i + 1 ∨ q i = p i - 1) ∧ ∀ j, j ≠ i → q j = p j

/-- Direction of a unit step, as an axis and a sign. -/
def SameDirection (a b c d : Grid) : Prop :=
  ∃ i : Fin 3, (b i - a i = d i - c i) ∧ (b i - a i = 1 ∨ b i - a i = -1) ∧
    ∀ j, j ≠ i → b j = a j ∧ d j = c j

/-- A lattice path from `s` to `t`. -/
def IsLatticePath (l : List Grid) (s t : Grid) : Prop :=
  l.head? = some s ∧ l.getLast? = some t ∧
    ∀ i, i + 1 < l.length → IsUnitStep l[i]! l[i + 1]!

/-- Number of bends along a lattice path. -/
noncomputable def bendCount (l : List Grid) : ℕ :=
  open Classical in
  ((List.range (l.length - 2)).filter fun i =>
    decide (¬ SameDirection l[i]! l[i + 1]! l[i + 1]! l[i + 2]!)).length

/-- Points occurring on a path. -/
def pathPoints (l : List Grid) : Set Grid := {p | p ∈ l}

/-- A drawing of a finite simple graph. -/
structure Drawing {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  pos : V → Grid
  pos_injective : Function.Injective pos
  route : V → V → List Grid
  route_path : ∀ ⦃u v⦄, G.Adj u v → IsLatticePath (route u v) (pos u) (pos v)
  route_symm : ∀ ⦃u v⦄, G.Adj u v → route v u = (route u v).reverse

/-- Every edge uses at most two bends. -/
def AtMostTwoBends {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : Drawing G) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → bendCount (D.route u v) ≤ 2

/-- Edge paths meet only at shared endpoints. -/
def PathsDisjoint {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : Drawing G) : Prop :=
  ∀ ⦃u v x y⦄, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    ∀ p, p ∈ pathPoints (D.route u v) → p ∈ pathPoints (D.route x y) →
      (p = D.pos u ∨ p = D.pos v) ∧ (p = D.pos x ∨ p = D.pos y) ∧
        (p = D.pos u ∨ p = D.pos v) ∧ ((u = x ∨ u = y) ∨ (v = x ∨ v = y))

/-- No edge path passes through a non-incident vertex. -/
def AvoidsVertices {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : Drawing G) : Prop :=
  ∀ ⦃u v w⦄, G.Adj u v → w ≠ u → w ≠ v → D.pos w ∉ pathPoints (D.route u v)

/--
**3D minimum-bend orthogonal drawings.**

Does every finite simple graph of maximum degree at most 6 have a 3D orthogonal
point-drawing with at most two bends on each edge?
-/
@[category research open, question, AMS 5 68]
theorem orthogonal_two_bend_drawing :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ 6) →
        ∃ D : Drawing G, AtMostTwoBends D ∧ PathsDisjoint D ∧ AvoidsVertices D := by
  sorry

/-- A one-point list is a path from that point to itself. -/
@[category test, AMS 5]
theorem latticePath_singleton (p : Grid) : IsLatticePath [p] p p := by
  simp [IsLatticePath]

/-- A path with fewer than three points has no bends. -/
@[category test, AMS 5]
theorem bendCount_pair (p q : Grid) : bendCount [p, q] = 0 := by
  simp [bendCount]

/-- Reversing a list preserves membership. -/
@[category test, AMS 5]
theorem mem_reverse_iff (l : List Grid) (p : Grid) : p ∈ l.reverse ↔ p ∈ l := by
  simp

/-- The empty graph has maximum degree at most 6. -/
@[category test, AMS 5]
theorem degree_bot_le_six {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    (⊥ : SimpleGraph V).degree v ≤ 6 := by
  simp

end OrthogonalBendDrawings
