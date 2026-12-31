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
# Generalised empty hexagon conjecture

For each `k` there is an integer `n` such that every set of at least `n` points in the
plane contains `k` collinear points or an empty convex hexagon.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/generalised_empty_hexagon_conjecture), Generalised Empty Hexagon Conjecture.
-/

@[expose] public section

namespace GeneralisedEmptyHexagon

abbrev Point := ℝ × ℝ

/-- `k` points of `P` lie on a common line. -/
def HasCollinear (P : Finset Point) (k : ℕ) : Prop :=
  ∃ L : Finset Point, L ⊆ P ∧ L.card = k ∧
    ∃ a b : Point, a ≠ b ∧ ∀ p ∈ L, ∃ t : ℝ, p = (1 - t) • a + t • b

/-- Six points are in convex position when none lies in the convex hull of the others. -/
def InConvexPosition (S : Finset Point) : Prop :=
  ∀ p ∈ S, p ∉ convexHull ℝ ((S.erase p : Finset Point) : Set Point)

/-- An empty convex hexagon in `P`: six points in convex position whose convex hull
contains no other point of `P`. -/
def HasEmptyHexagon (P : Finset Point) : Prop :=
  ∃ S : Finset Point, S ⊆ P ∧ S.card = 6 ∧ InConvexPosition S ∧
    ∀ p ∈ P, p ∈ convexHull ℝ (S : Set Point) → p ∈ S

/--
**Generalised empty hexagon conjecture.**

For each `k`, is there `n` such that every planar set of at least `n` points contains
`k` collinear points or an empty convex hexagon?
-/
@[category research open, question, AMS 52]
theorem generalised_empty_hexagon :
    ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, ∀ P : Finset Point,
      n ≤ P.card → HasCollinear P k ∨ HasEmptyHexagon P := by
  sorry

/-- A point lies on the line through itself and another point. -/
@[category test, AMS 52]
theorem mem_line_left (a b : Point) : ∃ t : ℝ, a = (1 - t) • a + t • b :=
  ⟨0, by simp⟩

/-- A point lies on the line through another point and itself. -/
@[category test, AMS 52]
theorem mem_line_right (a b : Point) : ∃ t : ℝ, b = (1 - t) • a + t • b :=
  ⟨1, by simp⟩

/-- The empty set has no empty hexagon. -/
@[category test, AMS 52]
theorem empty_no_hexagon : ¬ HasEmptyHexagon (∅ : Finset Point) := by
  rintro ⟨S, hS, hcard, -⟩
  have : S = ∅ := Finset.subset_empty.mp hS
  simp [this] at hcard

end GeneralisedEmptyHexagon
