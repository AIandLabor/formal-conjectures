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
# Nonplanar isosceles drawings of triangulations

The planar isosceles drawing problem was settled negatively by Frati in 2010.
The remaining question recorded there is whether every triangulation admits a
possibly nonplanar straight-line drawing in which every face is an isosceles triangle.

*Reference:* The Open Problems Project, Problem 69.
-/

@[expose] public section

namespace NonplanarIsoscelesDrawing

/-- A combinatorial triangulation: a finite graph together with its triangular faces. -/
structure Triangulation where
  V : Type
  fintype : Fintype V
  decidableEq : DecidableEq V
  graph : SimpleGraph V
  decidableAdj : DecidableRel graph.Adj
  faces : Finset (Finset V)
  face_card : ∀ f ∈ faces, f.card = 3
  face_edges : ∀ f ∈ faces, ∀ u ∈ f, ∀ v ∈ f, u ≠ v → graph.Adj u v
  faces_nonempty : faces.Nonempty
  edge_on_face : ∀ u v, graph.Adj u v → ∃ f ∈ faces, u ∈ f ∧ v ∈ f
  /-- Every edge of a spherical triangulation lies on exactly two faces. -/
  edge_two_faces : ∀ u v, graph.Adj u v →
    (faces.filter (fun f => u ∈ f ∧ v ∈ f)).card = 2
  connected : graph.Connected
  /-- Euler's formula for a triangulation of the sphere. -/
  euler : (Fintype.card V : ℤ) - (graph.edgeFinset.card : ℤ) + (faces.card : ℤ) = 2

attribute [instance] Triangulation.fintype Triangulation.decidableEq Triangulation.decidableAdj

/-- Squared Euclidean distance. -/
def sqDist (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Three points form an isosceles triangle if two of the three squared side lengths agree,
and the points are not collinear. -/
def Isosceles (p q r : ℝ × ℝ) : Prop :=
  (sqDist p q = sqDist q r ∨ sqDist q r = sqDist r p ∨ sqDist r p = sqDist p q) ∧
    (p.1 - q.1) * (r.2 - q.2) ≠ (p.2 - q.2) * (r.1 - q.1)

/--
**Nonplanar isosceles drawings.**

Does every triangulation admit an injective placement of its vertices in the plane such that
every face is an isosceles triangle? Crossings are allowed.
-/
@[category research open, question, AMS 5 52]
theorem nonplanar_isosceles_drawing :
    ∀ T : Triangulation,
      ∃ pos : T.V → ℝ × ℝ, Function.Injective pos ∧
        ∀ f ∈ T.faces, ∀ a ∈ f, ∀ b ∈ f, ∀ c ∈ f,
          a ≠ b → b ≠ c → a ≠ c → Isosceles (pos a) (pos b) (pos c) := by
  sorry

/-- Squared distance is symmetric. -/
@[category test, AMS 52]
theorem sqDist_comm (p q : ℝ × ℝ) : sqDist p q = sqDist q p := by
  simp [sqDist]
  ring

/-- Squared distance from a point to itself is zero. -/
@[category test, AMS 52]
theorem sqDist_self (p : ℝ × ℝ) : sqDist p p = 0 := by
  simp [sqDist]

/-- The triangle with vertices (0,0), (1,0), and (1,1) is isosceles. -/
@[category test, AMS 52]
theorem right_triangle_isosceles :
    Isosceles (0, 0) (1, 0) (1, 1) := by
  constructor
  · left
    simp [sqDist]
  · norm_num

end NonplanarIsoscelesDrawing
