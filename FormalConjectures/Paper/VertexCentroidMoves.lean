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
# Vertex-centroid moves

A vertex-centroid move translates one vertex of a polygon along the line through that vertex
and the centroid of the vertices.

Steve Gray asked whether every polygon can be turned into a regular polygon by a finite sequence
of such moves.

*References:*
* TOPP, Problem 60, *Transforming Polygons via Vertex-Centroid Moves*.
-/

@[expose] public section

namespace VertexCentroidMoves

abbrev Point := EuclideanSpace ℝ (Fin 2)

noncomputable def centroid {n : ℕ} (p : Fin n → Point) : Point :=
  (n : ℝ)⁻¹ • ∑ i, p i

/-- Move vertex `i` to the point that divides the segment from the vertex to the centroid
in the ratio `t`, allowing `t` outside `[0, 1]`. -/
noncomputable def move {n : ℕ} (p : Fin n → Point) (i : Fin n) (t : ℝ) : Fin n → Point :=
  Function.update p i ((1 - t) • p i + t • centroid p)

inductive Reachable {n : ℕ} : (Fin n → Point) → (Fin n → Point) → Prop
  | refl (p : Fin n → Point) : Reachable p p
  | step {p q : Fin n → Point} (i : Fin n) (t : ℝ) :
      Reachable p q → Reachable p (move q i t)

/-- A polygon is regular when all sides are equal and all vertices lie on one circle. -/
def IsRegular {n : ℕ} [NeZero n] (p : Fin n → Point) : Prop :=
  Function.Injective p ∧ 3 ≤ n ∧
    (∃ s : ℝ, 0 < s ∧ ∀ i : Fin n, dist (p i) (p (i + 1)) = s) ∧
    (∃ (c : Point) (r : ℝ), 0 < r ∧ ∀ i : Fin n, dist (p i) c = r)

/--
**Vertex-centroid moves.**

Can every polygon with at least three vertices be transformed into a regular polygon
by finitely many vertex-centroid moves?
-/
@[category research open, question, AMS 52]
theorem vertex_centroid_moves :
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ p : Fin n → Point, Function.Injective p →
      ∃ q : Fin n → Point, Reachable p q ∧ IsRegular q := by
  sorry

/-- Doing nothing is a reachable transformation. -/
@[category test, AMS 52]
theorem reachable_refl {n : ℕ} (p : Fin n → Point) : Reachable p p :=
  Reachable.refl p

/-- A single move is reachable. -/
@[category test, AMS 52]
theorem reachable_move {n : ℕ} (p : Fin n → Point) (i : Fin n) (t : ℝ) :
    Reachable p (move p i t) :=
  Reachable.step i t (Reachable.refl p)

/-- The zero move leaves the chosen vertex where it is. -/
@[category test, AMS 52]
theorem move_zero {n : ℕ} (p : Fin n → Point) (i : Fin n) : move p i 0 = p := by
  funext j
  by_cases h : j = i
  · subst h
    simp [move]
  · simp [move, h]

/-- A regular polygon has at least three vertices. -/
@[category test, AMS 52]
theorem regular_three {n : ℕ} [NeZero n] {p : Fin n → Point} (h : IsRegular p) : 3 ≤ n :=
  h.2.1

end VertexCentroidMoves
