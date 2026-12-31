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
# Rectangling a rectangle

R. Nandakumar asked whether a rectangle can be partitioned into finitely many rectangular pieces
of equal area whose perimeters are all different. A spiral of seven rectangles settles the
question when side lengths may be irrational. The case in which every side length is rational
remains open.

*References:*
* TOPP, Problem 78, *Rectangling a Rectangle*.
-/

@[expose] public section

namespace RectanglingRectangle

/-- An axis-aligned rectangle, recorded by opposite corners. -/
structure Rect where
  x1 : ℚ
  y1 : ℚ
  x2 : ℚ
  y2 : ℚ

def Rect.Valid (R : Rect) : Prop := R.x1 < R.x2 ∧ R.y1 < R.y2

def Rect.width (R : Rect) : ℚ := R.x2 - R.x1

def Rect.height (R : Rect) : ℚ := R.y2 - R.y1

def Rect.area (R : Rect) : ℚ := R.width * R.height

def Rect.perimeter (R : Rect) : ℚ := 2 * (R.width + R.height)

/-- Interiors of two rectangles are disjoint. -/
def Rect.DisjointInterior (R S : Rect) : Prop :=
  R.x2 ≤ S.x1 ∨ S.x2 ≤ R.x1 ∨ R.y2 ≤ S.y1 ∨ S.y2 ≤ R.y1

def Rect.Inside (R S : Rect) : Prop :=
  S.x1 ≤ R.x1 ∧ R.x2 ≤ S.x2 ∧ S.y1 ≤ R.y1 ∧ R.y2 ≤ S.y2

/-- The pieces partition the outer rectangle: they lie inside it, have disjoint interiors,
and their areas add up to the area of the outer rectangle. -/
def Partitions (outer : Rect) {n : ℕ} (pieces : Fin n → Rect) : Prop :=
  outer.Valid ∧ (∀ i, (pieces i).Valid ∧ (pieces i).Inside outer) ∧
    (∀ i j, i ≠ j → (pieces i).DisjointInterior (pieces j)) ∧
    ∑ i, (pieces i).area = outer.area

/--
**Rectangling a rectangle, rational case.**

Does there exist a rectangle, with rational coordinates, partitioned into finitely many
rectangular pieces of equal area and pairwise different perimeters?
-/
@[category research open, question, AMS 52]
theorem rectangling_rectangle_rational :
    ∃ (outer : Rect) (n : ℕ) (pieces : Fin n → Rect),
      2 ≤ n ∧ Partitions outer pieces ∧
        (∀ i j, (pieces i).area = (pieces j).area) ∧
        (∀ i j, i ≠ j → (pieces i).perimeter ≠ (pieces j).perimeter) := by
  sorry

/-- A rectangle with positive width and height is valid. -/
@[category test, AMS 52]
theorem valid_of_lt {R : Rect} (hx : R.x1 < R.x2) (hy : R.y1 < R.y2) : R.Valid :=
  ⟨hx, hy⟩

/-- Width is positive on a valid rectangle. -/
@[category test, AMS 52]
theorem width_pos {R : Rect} (h : R.Valid) : 0 < R.width := sub_pos.mpr h.1

/-- Area is positive on a valid rectangle. -/
@[category test, AMS 52]
theorem area_pos {R : Rect} (h : R.Valid) : 0 < R.area :=
  mul_pos (width_pos h) (sub_pos.mpr h.2)

/-- A rectangle is inside itself. -/
@[category test, AMS 52]
theorem inside_self (R : Rect) : R.Inside R :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

end RectanglingRectangle
