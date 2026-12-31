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
# TOPP Problem 44: 3-colorability of arrangements of great circles

Is the arrangement graph of great circles on the sphere always vertex (3)-colorable?
The arrangement graph has a vertex for each intersection point and an edge for each arc
directly connecting two intersection points. No three circles meet at a point, so the
graph is (4)-regular.

*References:*
* [TOPP 44](https://topp.openproblem.net/p44), 3-colorability of arrangements of great circles.
-/

@[expose] public section

namespace GreatCircleArrangements

abbrev Vec := EuclideanSpace ℝ (Fin 3)

/-- A great circle is the intersection of the unit sphere with a plane through the origin,
recorded by a nonzero normal. -/
def GreatCircle := {v : Vec // v ≠ 0}

/-- (p) lies on the great circle with normal (n). -/
def OnCircle (n : GreatCircle) (p : Vec) : Prop :=
  ‖p‖ = 1 ∧ inner ℝ n.1 p = 0

/-- No three circles of the finite arrangement meet at one point. -/
def NoThreeConcurrent (C : Finset GreatCircle) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → a ≠ c → b ≠ c →
    ∀ p : Vec, OnCircle a p → OnCircle b p → OnCircle c p → False

/-- Distinct circles meet in exactly two antipodal points. A vertex is an intersection
point of two distinct circles of the arrangement. -/
def IsVertex (C : Finset GreatCircle) (p : Vec) : Prop :=
  ‖p‖ = 1 ∧ ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ OnCircle a p ∧ OnCircle b p

/-- Two vertices are adjacent when they lie on a common circle and no other vertex of the
arrangement lies on the open minor arc between them. A point of that circle lies on the
open minor arc from `p` to `q` precisely when it is a positive combination of `p` and `q`,
which is well-defined because `p` and `q` are not antipodal. -/
def Adjacent (C : Finset GreatCircle) (p q : Vec) : Prop :=
  IsVertex C p ∧ IsVertex C q ∧ p ≠ q ∧ p ≠ -q ∧
    ∃ a ∈ C, OnCircle a p ∧ OnCircle a q ∧
      ∀ r : Vec, IsVertex C r → OnCircle a r → r ≠ p → r ≠ q →
        ¬ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ r = s • p + t • q

/-- A proper vertex (3)-coloring of the arrangement graph. -/
def ThreeColorable (C : Finset GreatCircle) : Prop :=
  ∃ color : Vec → Fin 3, ∀ p q, Adjacent C p q → color p ≠ color q

/--
**TOPP 44.**

Is the arrangement graph of great circles on the sphere always vertex (3)-colorable,
assuming no three circles meet at a point?
-/
@[category research open, question, AMS 5 52]
theorem great_circle_arrangements_three_colorable
    (C : Finset GreatCircle) (h : NoThreeConcurrent C) :
    ThreeColorable C := by
  sorry

/-- A point on the unit sphere has norm one. -/
@[category test, AMS 52]
theorem sphere_norm (p : Vec) (hp : ‖p‖ = 1) : ‖p‖ = 1 := hp

/-- Antipodal points are distinct on the unit sphere. -/
@[category test, AMS 52]
theorem antipodal_ne {p : Vec} (hp : ‖p‖ = 1) : p ≠ -p := by
  intro h
  have h2 : p + p = 0 := by
    nth_rw 2 [h]
    simp
  have hs : (2 : ℝ) • p = 0 := by simpa [two_smul] using h2
  have hn := congrArg norm hs
  simp [norm_smul, hp] at hn

/-- An empty arrangement has no adjacent vertices, so it is 3-colorable. -/
@[category test, AMS 5]
theorem empty_threeColorable : ThreeColorable (∅ : Finset GreatCircle) := by
  refine ⟨fun _ => 0, ?_⟩
  intro p q hpq
  rcases hpq with ⟨⟨_, a, ha, _⟩, _⟩
  simp at ha

/-- Adjacency is symmetric. -/
@[category test, AMS 5]
theorem adjacent_symm {C : Finset GreatCircle} {p q : Vec} (h : Adjacent C p q) :
    Adjacent C q p := by
  rcases h with ⟨hp, hq, hpq, hanti, a, ha, hap, haq, harc⟩
  refine ⟨hq, hp, hpq.symm, ?_, a, ha, haq, hap, ?_⟩
  · intro hqp
    apply hanti
    calc p = -(-p) := by simp
      _ = -q := by rw [← hqp]
  · intro r hr har hrp hrq ⟨s, t, hs, ht, hrst⟩
    exact harc r hr har hrq hrp ⟨t, s, ht, hs, by simpa [add_comm] using hrst⟩

end GreatCircleArrangements
