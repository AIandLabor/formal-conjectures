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
# TOPP Problem 64: edge-unfolding polycubes

Is there a genus-zero orthogonal polyhedron built from unit cubes, glued face to face,
that cannot be edge-unfolded when every cube edge on the surface may be cut?

*References:*
* [TOPP 64](https://topp.openproblem.net/p64), Edge-Unfolding Polycubes.
-/

@[expose] public section

namespace EdgeUnfoldingPolycubes

abbrev Cell := ℤ × ℤ × ℤ
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- An axis direction: axis `0`, `1` or `2`, and a side. -/
abbrev Dir := Fin 3 × Bool

/-- The neighbouring cell across the face in direction `d`. -/
def neighbor (c : Cell) (d : Dir) : Cell :=
  let s : ℤ := if d.2 then 1 else -1
  if d.1 = 0 then (c.1 + s, c.2.1, c.2.2)
  else if d.1 = 1 then (c.1, c.2.1 + s, c.2.2)
  else (c.1, c.2.1, c.2.2 + s)

/-- Two cells share a face. -/
def FaceAdjacent (a b : Cell) : Prop :=
  ∃ d : Dir, neighbor a d = b

/-- A polycube is a nonempty finite set of unit cubes, connected through shared faces. -/
def IsPolycube (P : Finset Cell) : Prop :=
  P.Nonempty ∧
    ∀ a ∈ P, ∀ b ∈ P,
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ FaceAdjacent x y) a b

/-- A boundary face: a cell of `P` and a direction whose neighbour is outside `P`. -/
def IsBoundaryFace (P : Finset Cell) (c : Cell) (d : Dir) : Prop :=
  c ∈ P ∧ neighbor c d ∉ P

/-- The unit cube with minimal corner `c`. -/
def cubeSet (c : Cell) : Set Space :=
  {x | (c.1 : ℝ) ≤ x 0 ∧ x 0 ≤ (c.1 : ℝ) + 1 ∧
    (c.2.1 : ℝ) ≤ x 1 ∧ x 1 ≤ (c.2.1 : ℝ) + 1 ∧
    (c.2.2 : ℝ) ≤ x 2 ∧ x 2 ≤ (c.2.2 : ℝ) + 1}

/-- The coordinate plane value of the face of `c` in direction `d`. -/
def faceCoord (c : Cell) (d : Dir) : ℝ :=
  let base : ℝ := if d.1 = 0 then c.1 else if d.1 = 1 then c.2.1 else c.2.2
  if d.2 then base + 1 else base

/-- The boundary square of cell `c` in direction `d`. -/
def boundarySquare (c : Cell) (d : Dir) : Set Space :=
  {x ∈ cubeSet c | x d.1 = faceCoord c d}

open scoped Classical in
/-- Boundary faces of a polycube. -/
noncomputable def boundaryFaces (P : Finset Cell) : Finset (Cell × Dir) :=
  (P.product (Finset.univ : Finset Dir)).filter fun f => IsBoundaryFace P f.1 f.2

/-- The boundary surface. -/
def Surface (P : Finset Cell) : Set Space :=
  ⋃ f ∈ boundaryFaces P, boundarySquare f.1 f.2

/-- A boundary point lies on a cube edge when at least two coordinates are integers. -/
def OnCubeEdge (P : Finset Cell) (x : Space) : Prop :=
  x ∈ Surface P ∧
    (((∃ z : ℤ, x 0 = z) ∧ (∃ z : ℤ, x 1 = z)) ∨
     ((∃ z : ℤ, x 0 = z) ∧ (∃ z : ℤ, x 2 = z)) ∨
     ((∃ z : ℤ, x 1 = z) ∧ (∃ z : ℤ, x 2 = z)))

open scoped Classical in
/-- Grid vertices on the boundary. -/
noncomputable def gridVertices (P : Finset Cell) : Finset Space :=
  let coords := P.biUnion fun c =>
    ({c.1, c.1 + 1} : Finset ℤ).product
      (({c.2.1, c.2.1 + 1} : Finset ℤ).product ({c.2.2, c.2.2 + 1} : Finset ℤ))
  (coords.image fun p =>
    (WithLp.toLp 2 ![(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)] : Space)).filter
      fun x => x ∈ Surface P

/-- A grid edge joins two boundary grid vertices one unit apart along one axis. -/
def IsGridEdge (P : Finset Cell) (a b : Space) : Prop :=
  a ∈ gridVertices P ∧ b ∈ gridVertices P ∧ a ≠ b ∧
    dist a b = 1 ∧
    (∃ i : Fin 3, ∀ j : Fin 3, j ≠ i → a j = b j) ∧
    ∀ t : ℝ, 0 < t → t < 1 → (1 - t) • a + t • b ∈ Surface P

open scoped Classical in
noncomputable def gridEdges (P : Finset Cell) : Finset (Finset Space) :=
  (((gridVertices P).product (gridVertices P)).image
      (fun p => ({p.1, p.2} : Finset Space))).filter
    fun e => ∃ a ∈ e, ∃ b ∈ e, IsGridEdge P a b

/-- Genus zero: the boundary grid is a connected combinatorial sphere. -/
def GenusZero (P : Finset Cell) : Prop :=
  (gridVertices P).card + (boundaryFaces P).card = (gridEdges P).card + 2 ∧
    ∀ a ∈ gridVertices P, ∀ b ∈ gridVertices P,
      Relation.ReflTransGen (fun x y => IsGridEdge P x y ∨ IsGridEdge P y x) a b

/-- The closed segment joining two points. -/
def Seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) : Set E :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • a + t • b}

/-- A simple closed polygonal curve. -/
def IsSimpleClosedPolygonal (pts : List Plane) : Prop :=
  3 ≤ pts.length ∧
    (∀ i : ℕ, i < pts.length →
      pts.getD i 0 ≠ pts.getD ((i + 1) % pts.length) 0) ∧
    ∀ i j : ℕ, i < pts.length → j < pts.length → i < j →
      let a := pts.getD i 0
      let b := pts.getD ((i + 1) % pts.length) 0
      let c := pts.getD j 0
      let d := pts.getD ((j + 1) % pts.length) 0
      let adjacent := j = i + 1 ∨ (i = 0 ∧ j + 1 = pts.length)
      if adjacent then
        Seg a b ∩ Seg c d ⊆ {a, b, c, d} ∧ (Seg a b ∩ Seg c d).Nonempty
      else
        Disjoint (Seg a b) (Seg c d)

def PolygonBoundary (pts : List Plane) : Set Plane :=
  {x | ∃ i : ℕ, i < pts.length ∧
      x ∈ Seg (pts.getD i 0) (pts.getD ((i + 1) % pts.length) 0)}

def IsSimplePolygon (pts : List Plane) (Q : Set Plane) : Prop :=
  IsSimpleClosedPolygonal pts ∧
    IsCompact Q ∧ IsConnected Q ∧
    frontier Q = PolygonBoundary pts ∧
    Q = closure (interior Q)

/-- An edge unfolding: a simple polygonal net mapped onto the boundary, injective on its
interior, locally distance-preserving on each boundary square, with the net boundary
mapped into the cube-edge grid. -/
def HasEdgeUnfolding (P : Finset Cell) : Prop :=
  ∃ (pts : List Plane) (Q : Set Plane) (ψ : Plane → Space),
    IsSimplePolygon pts Q ∧
    ContinuousOn ψ Q ∧
    Set.MapsTo ψ Q (Surface P) ∧
    ψ '' Q = Surface P ∧
    Set.InjOn ψ (interior Q) ∧
    ψ '' frontier Q ⊆ {x | OnCubeEdge P x} ∧
    ∀ f ∈ boundaryFaces P, ∀ x ∈ Q, ∀ y ∈ Q,
      Seg x y ⊆ Q →
      (∀ z ∈ Seg x y, ψ z ∈ boundarySquare f.1 f.2) →
        dist x y = dist (ψ x) (ψ y)

/--
**TOPP 64.**

Is there a genus-zero polycube that has no edge unfolding, when every cube edge on the
surface may be cut?
-/
@[category research open, question, AMS 52]
theorem edge_unfolding_polycubes :
    ∃ P : Finset Cell, IsPolycube P ∧ GenusZero P ∧ ¬ HasEdgeUnfolding P := by
  sorry

/-- A single cube is face-connected. -/
@[category test, AMS 52]
theorem singleton_polycube : IsPolycube {(0, 0, 0)} := by
  refine ⟨by simp, ?_⟩
  intro a ha b hb
  simp at ha hb
  subst ha; subst hb
  exact Relation.ReflTransGen.refl

/-- The left endpoint lies on its segment. -/
@[category test, AMS 52]
theorem left_mem_seg (a : Plane) : a ∈ Seg a a :=
  ⟨0, by norm_num, by norm_num, by simp⟩

/-- The right endpoint lies on its segment. -/
@[category test, AMS 52]
theorem right_mem_seg (a b : Plane) : b ∈ Seg a b :=
  ⟨1, by norm_num, by norm_num, by simp⟩

end EdgeUnfoldingPolycubes
