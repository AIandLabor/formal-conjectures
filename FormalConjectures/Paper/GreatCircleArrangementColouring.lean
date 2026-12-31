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
# 3-colourability of arrangements of great circles

Consider finitely many great circles on the sphere, with no two equal and no three meeting
at a point. The arrangement graph has a vertex for each intersection point and an edge for
each arc that directly connects two intersection points. This graph is 4-regular and planar.

Felsner, Hurtado, Noy and Streinu conjectured that every such arrangement graph is
3-colourable. The same question asks whether every zonohedron is face 3-colourable.
Arrangements of ordinary circles can need four colours, so the great-circle hypothesis matters.

The conjecture is still listed as open. A stronger antipodal 3-colouring conjecture was
disproved in 2026, but that does not settle ordinary 3-colourability.

*References:*
* S. Felsner, F. Hurtado, M. Noy and I. Streinu, *Hamiltonicity and colorings of arrangement graphs*,
  Discrete Appl. Math. 154 (2006), 2470-2483.
* Open Problem Garden, *3-Colourability of Arrangements of Great Circles*.
* TOPP, Problem 44, *3-Colorability of Arrangements of Great Circles*.
-/

@[expose] public section

namespace GreatCircleArrangements

abbrev Vec3 := Fin 3 → ℝ

def dot (a b : Vec3) : ℝ := ∑ i, a i * b i

def cross (a b : Vec3) : Vec3 :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

def orient (n a b : Vec3) : ℝ := dot (cross a b) n

/-- A point of the unit sphere. -/
def OnSphere (x : Vec3) : Prop := dot x x = 1

/-- `x` lies on the great circle with normal `n`. -/
def OnCircle (n x : Vec3) : Prop := OnSphere x ∧ dot x n = 0

/-- No two normals are parallel, and no three normals are linearly dependent. -/
def SimpleArrangement {m : ℕ} (n : Fin m → Vec3) : Prop :=
  (∀ i, n i ≠ 0) ∧
  (∀ i j, i ≠ j → cross (n i) (n j) ≠ 0) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → dot (n i) (cross (n j) (n k)) ≠ 0)

/-- An intersection point of the arrangement: a sphere point lying on two distinct circles. -/
def IsVertex {m : ℕ} (n : Fin m → Vec3) (x : Vec3) : Prop :=
  OnSphere x ∧ ∃ i j : Fin m, i ≠ j ∧ dot x (n i) = 0 ∧ dot x (n j) = 0

/-- `z` lies on the open arc from `x` to `y` traced in the positive direction around the
circle with normal `n`. -/
def OnPositiveArc (n x y z : Vec3) : Prop :=
  OnCircle n z ∧ z ≠ x ∧ z ≠ y ∧
    if y = -x then 0 < orient n x z
    else if 0 < orient n x y then 0 < orient n x z ∧ 0 < orient n z y
    else 0 < orient n x z ∨ 0 < orient n z y

/-- `z` lies on one of the two open arcs of the circle with normal `n` joining `x` and `y`. -/
def OnArcBetween (n x y z : Vec3) : Prop :=
  OnPositiveArc n x y z ∨ OnPositiveArc n y x z

/-- Two arrangement vertices are adjacent when some circle contains both and one of the arcs
between them contains no other arrangement vertex. -/
def Adjacent {m : ℕ} (n : Fin m → Vec3) (x y : Vec3) : Prop :=
  IsVertex n x ∧ IsVertex n y ∧ x ≠ y ∧
    ∃ i : Fin m, OnCircle (n i) x ∧ OnCircle (n i) y ∧
      ((∀ z, IsVertex n z → ¬ OnPositiveArc (n i) x y z) ∨
       (∀ z, IsVertex n z → ¬ OnPositiveArc (n i) y x z))

/--
**3-colourability of arrangements of great circles.**

Is every simple arrangement of great circles 3-colourable on its arrangement graph?
-/
@[category research open, question, AMS 5 52]
theorem great_circle_arrangement_three_colourable :
    ∀ m : ℕ, ∀ n : Fin m → Vec3, SimpleArrangement n →
      ∃ c : Vec3 → Fin 3, ∀ x y, Adjacent n x y → c x ≠ c y := by
  sorry

/-- The dot product is symmetric. -/
@[category test, AMS 5 52]
theorem dot_comm (a b : Vec3) : dot a b = dot b a := by
  simp [dot, mul_comm]

/-- The cross product is orthogonal to its first argument. -/
@[category test, AMS 5 52]
theorem dot_cross_self (a b : Vec3) : dot a (cross a b) = 0 := by
  simp [dot, cross, Fin.sum_univ_three]
  ring

/-- A vertex of an arrangement lies on the sphere. -/
@[category test, AMS 5 52]
theorem vertex_onSphere {m : ℕ} {n : Fin m → Vec3} {x : Vec3} (h : IsVertex n x) :
    OnSphere x :=
  h.1

/-- Adjacent vertices are distinct. -/
@[category test, AMS 5 52]
theorem adjacent_ne {m : ℕ} {n : Fin m → Vec3} {x y : Vec3} (h : Adjacent n x y) : x ≠ y :=
  h.2.2.1

end GreatCircleArrangements
