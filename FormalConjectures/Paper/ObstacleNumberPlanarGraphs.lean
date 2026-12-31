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
# Obstacle numbers of planar graphs

An obstacle representation of a graph places its vertices at distinct points of the plane,
in general position and outside the obstacles, together with finitely many connected polygonal
obstacles. Two vertices are adjacent exactly when the segment joining them meets no obstacle.
The obstacle number of a graph is the least number of obstacles in such a representation.

Alpert, Koch and Laison introduced this invariant. Gimbel, Ossona de Mendez and Valtr asked
whether the obstacle number of planar graphs is bounded by a constant. The icosahedron has
obstacle number 2, and outerplanar graphs have bounded obstacle number, but the boundedness
question for all planar graphs remains open.

*References:*
* H. Alpert, C. Koch and J. D. Laison, *Obstacle numbers of graphs*, Discrete Comput. Geom. 44
  (2010), 223--244.
* J. Gimbel, P. Ossona de Mendez and P. Valtr, *Obstacle numbers of planar graphs*,
  [arXiv:1706.06992](https://arxiv.org/abs/1706.06992).
* Open Problem Garden, *Obstacle number of planar graphs*,
  [openproblemgarden.org](https://www.openproblemgarden.org/op/obstacle_number_of_planar_graphs).
-/

@[expose] public section

open SimpleGraph

namespace ObstacleNumberPlanarGraphs

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A straight-line planar drawing, used as the definition of planarity via Fáry's theorem. -/
def HasPlanarDrawing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → Plane, Function.Injective p ∧
    (∀ a b v, G.Adj a b → p v ∈ segment ℝ (p a) (p b) → v = a ∨ v = b) ∧
    (∀ a b c d, G.Adj a b → G.Adj c d → ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      ∀ x ∈ segment ℝ (p a) (p b), x ∈ segment ℝ (p c) (p d) →
        ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = p v)

/-- A connected compact union of triangles, used as a polygonal obstacle. -/
def IsPolygonalObstacle (O : Set Plane) : Prop :=
  IsCompact O ∧ IsConnected O ∧
    ∃ T : Finset (Fin 3 → Plane), O = ⋃ t ∈ T, convexHull ℝ (Set.range t)

/-- No three of the placed points are collinear. -/
def InGeneralPosition {n : ℕ} (p : Fin n → Plane) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    p c ∉ affineSpan ℝ ({p a, p b} : Set Plane)

/-- `G` has an obstacle representation with exactly `k` obstacles. -/
def ObstacleRepresentableExactly {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ p : Fin n → Plane, Function.Injective p ∧ InGeneralPosition p ∧
    ∃ O : Fin k → Set Plane,
      (∀ i, IsPolygonalObstacle (O i)) ∧
      (∀ i j, i ≠ j → Disjoint (O i) (O j)) ∧
      (∀ v i, p v ∉ O i) ∧
      ∀ a b, a ≠ b →
        (G.Adj a b ↔ ∀ i, Disjoint (segment ℝ (p a) (p b)) (O i))


/-- A graph has an obstacle representation with at most k obstacles. -/
def ObstacleRepresentable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ m ≤ k, ObstacleRepresentableExactly G m

/--
**Obstacle number of planar graphs.**

Is there a constant `C` such that every planar graph has an obstacle representation with at
most `C` obstacles?
-/
@[category research open, question, AMS 5 52]
theorem obstacle_number_planar_graphs :
    ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      HasPlanarDrawing G → ObstacleRepresentable G C := by
  sorry

/-- A straight-line drawing of a graph with no edges is planar. -/
@[category test, AMS 5]
theorem bot_hasPlanarDrawing (n : ℕ) : HasPlanarDrawing (⊥ : SimpleGraph (Fin n)) := by
  refine ⟨fun i => EuclideanSpace.single 0 (i.1 : ℝ), ?_, ?_, ?_⟩
  · intro i j h
    have : (i.1 : ℝ) = j.1 := by
      simpa using congrArg (fun x : Plane => x 0) h
    exact Fin.ext (Nat.cast_injective this)
  · intro a b v hab
    exact hab.elim
  · intro a b c d hab
    exact hab.elim

/-- The empty set is not connected, so it is not a polygonal obstacle. -/
@[category test, AMS 52]
theorem empty_not_polygonalObstacle : ¬ IsPolygonalObstacle (∅ : Set Plane) := by
  intro h
  exact h.2.1.1.ne_empty rfl

/-- Segments are symmetric. -/
@[category test, AMS 52]
theorem segment_symm_plane (p q : Plane) : segment ℝ p q = segment ℝ q p :=
  segment_symm ℝ p q

/-- The empty graph on no vertices is planar. -/
@[category test, AMS 5]
theorem bot_zero_hasPlanarDrawing : HasPlanarDrawing (⊥ : SimpleGraph (Fin 0)) :=
  bot_hasPlanarDrawing 0

end ObstacleNumberPlanarGraphs
