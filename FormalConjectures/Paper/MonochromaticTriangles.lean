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
# Monochromatic triangles in colourings of the plane

Ron Graham asked whether, for every triangle `T`, the plane can be coloured with three colours
so that no congruent copy of `T` has all three vertices the same colour.

*References:*
* TOPP, Problem 58, *Monochromatic Triangles*.
-/

@[expose] public section

namespace MonochromaticTriangles

abbrev Point := EuclideanSpace ℝ (Fin 2)

def orient (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- A nondegenerate triangle, given by three noncollinear points. -/
def IsTriangle (a b c : Point) : Prop :=
  orient a b c ≠ 0

/-- `x`, `y`, `z` are a congruent copy of the triangle `a`, `b`, `c`. -/
def CongruentCopy (a b c x y z : Point) : Prop :=
  dist x y = dist a b ∧ dist y z = dist b c ∧ dist z x = dist c a

/-- A colouring has no monochromatic congruent copy of the given triangle. -/
def AvoidsMonochromatic (colour : Point → Fin 3) (a b c : Point) : Prop :=
  ∀ x y z : Point, CongruentCopy a b c x y z →
    ¬ (colour x = colour y ∧ colour y = colour z)

/--
**Graham's monochromatic triangles problem.**

For every triangle, is there a 3-colouring of the plane with no monochromatic congruent copy?
-/
@[category research open, question, AMS 5 52]
theorem monochromatic_triangles :
    ∀ a b c : Point, IsTriangle a b c →
      ∃ colour : Point → Fin 3, AvoidsMonochromatic colour a b c := by
  sorry

/-- The orientation determinant vanishes on repeated points. -/
@[category test, AMS 5 52]
theorem orient_self (a b : Point) : orient a b b = 0 := by
  simp [orient]
  ring

/-- Congruence of copies is reflexive. -/
@[category test, AMS 5 52]
theorem congruentCopy_self (a b c : Point) : CongruentCopy a b c a b c :=
  ⟨rfl, rfl, rfl⟩

/-- Distances are symmetric. -/
@[category test, AMS 5 52]
theorem dist_symm' (a b : Point) : dist a b = dist b a :=
  dist_comm a b

/-- A monochromatic copy is monochromatic after swapping the first two colours? The constant colouring has a monochromatic copy of every triangle. -/
@[category test, AMS 5 52]
theorem constant_not_avoids (a b c : Point) :
    ¬ AvoidsMonochromatic (fun _ : Point => (0 : Fin 3)) a b c := by
  intro h
  exact h a b c (congruentCopy_self a b c) ⟨rfl, rfl⟩

end MonochromaticTriangles
