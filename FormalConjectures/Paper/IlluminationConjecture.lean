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
# The illumination conjecture

A direction `v` illuminates a boundary point `x` of a convex body when the ray from `x` in
direction `v` immediately enters the interior. The illumination number is the smallest number
of directions that illuminate every boundary point.

Hadwiger and Boltyanski conjectured that every convex body in `ℝ^d` can be illuminated by
`2^d` directions, and that `2^d` is necessary for the cube.

*References:*
* H. Hadwiger, *Ungelöste Probleme Nr. 20*, Elemente der Mathematik 12 (1957), 121.
* V. Boltyanski, *The problem of illuminating the boundary of a convex body*,
  Izv. Mold. Fil. Akad. Nauk SSSR (1960), 77–84.
-/

@[expose] public section

namespace IlluminationConjecture

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A convex body is a compact convex set with nonempty interior. -/
def IsConvexBody {d : ℕ} (K : Set (Space d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- Direction `v` illuminates boundary point `x` of `K`. -/
def Illuminates {d : ℕ} (K : Set (Space d)) (v x : Space d) : Prop :=
  v ≠ 0 ∧ ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → x + t • v ∈ interior K

/-- The directions in `V` illuminate the whole boundary of `K`. -/
def IlluminatesBoundary {d : ℕ} (K : Set (Space d)) (V : Set (Space d)) : Prop :=
  ∀ x ∈ frontier K, ∃ v ∈ V, Illuminates K v x

/--
**Illumination conjecture.**

Can every convex body in `ℝ^d`, for `d ≥ 2`, be illuminated by at most `2^d` directions?
-/
@[category research open, question, AMS 52]
theorem illumination_conjecture :
    ∀ d : ℕ, 2 ≤ d → ∀ K : Set (Space d), IsConvexBody K →
      ∃ V : Finset (Space d), V.card ≤ 2 ^ d ∧ IlluminatesBoundary K (V : Set (Space d)) := by
  sorry

/-- The zero direction illuminates no point. -/
@[category test, AMS 52]
theorem zero_not_illuminates {d : ℕ} (K : Set (Space d)) (x : Space d) :
    ¬ Illuminates K 0 x := by
  intro h
  exact h.1 rfl

/-- A closed ball is compact. -/
@[category test, AMS 52]
theorem closedBall_compact {d : ℕ} (c : Space d) (r : ℝ) :
    IsCompact (Metric.closedBall c r) :=
  isCompact_closedBall c r

/-- The interior of a set is contained in the set. -/
@[category test, AMS 52]
theorem interior_subset_self {d : ℕ} (K : Set (Space d)) : interior K ⊆ K :=
  interior_subset

/-- If no direction in `V` illuminates a boundary point, then `V` does not illuminate the boundary. -/
@[category test, AMS 52]
theorem not_illuminatesBoundary_of_miss {d : ℕ} {K : Set (Space d)} {V : Set (Space d)}
    {x : Space d} (hx : x ∈ frontier K) (h : ∀ v ∈ V, ¬ Illuminates K v x) :
    ¬ IlluminatesBoundary K V := by
  intro hV
  rcases hV x hx with ⟨v, hv, hi⟩
  exact h v hv hi

end IlluminationConjecture
