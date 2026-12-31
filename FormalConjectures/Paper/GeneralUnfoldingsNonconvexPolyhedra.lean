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
# General unfoldings of nonconvex polyhedra

A general unfolding cuts a closed polyhedron along its surface, not necessarily along edges,
and flattens it into one non-overlapping polygon. Every convex polyhedron has such an
unfolding. It is open whether every closed polyhedron, including nonconvex ones, does.

The surface is recorded as a finite triangulated closed polyhedral surface of Euler
characteristic two, so that it is a topological sphere.

*References:*
* [TOPP 43](https://topp.openproblem.net/p43), General Unfoldings of Nonconvex Polyhedra.
-/

@[expose] public section

namespace GeneralUnfoldingsNonconvexPolyhedra

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A triangle is a triple of points. -/
abbrev Triangle := Space × Space × Space

/-- The filled triangle spanned by three points. -/
def triSet (t : Triangle) : Set Space :=
  convexHull ℝ ({t.1, t.2.1, t.2.2} : Set Space)

/-- The three vertices of a triangle. -/
noncomputable def triVerts (t : Triangle) : Finset Space :=
  {t.1, t.2.1, t.2.2}

/-- The three edges of a triangle, as unordered pairs. -/
noncomputable def triEdges (t : Triangle) : Finset (Finset Space) :=
  {{t.1, t.2.1}, {t.1, t.2.2}, {t.2.1, t.2.2}}

/-- A triangle is nondegenerate when its three vertices are affinely independent. -/
def Nondegenerate (t : Triangle) : Prop :=
  AffineIndependent ℝ ![t.1, t.2.1, t.2.2]

/-- The closed segment joining two points. -/
def Seg {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) : Set E :=
  {x | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) • a + s • b}

/-- Two triangles meet properly when their intersection is the convex hull of their shared vertices. -/
def ProperIntersection (t u : Triangle) : Prop :=
  t = u ∨ triSet t ∩ triSet u = convexHull ℝ ((triVerts t ∩ triVerts u : Finset Space) : Set Space)

/-- The surface carried by a finite set of triangles. -/
def Surface (T : Finset Triangle) : Set Space :=
  ⋃ t ∈ T, triSet t

/-- Vertices of the triangulation. -/
noncomputable def vertices (T : Finset Triangle) : Finset Space :=
  T.biUnion triVerts

/-- Edges of the triangulation. -/
noncomputable def edges (T : Finset Triangle) : Finset (Finset Space) :=
  T.biUnion triEdges


/-- Neighbours of a vertex: the other vertices of incident triangles. -/
noncomputable def linkVerts (T : Finset Triangle) (v : Space) : Finset Space :=
  (vertices T).filter fun w => w ≠ v ∧ ∃ t ∈ T, v ∈ triVerts t ∧ w ∈ triVerts t

/-- Link edges at a vertex: edges of incident triangles that do not contain the vertex. -/
noncomputable def linkEdges (T : Finset Triangle) (v : Space) : Finset (Finset Space) :=
  (edges T).filter fun e => v ∉ e ∧ ∃ t ∈ T, v ∈ triVerts t ∧ e ∈ triEdges t

/-- The link of `v` is a single cycle: connected, and every link vertex lies on exactly two link edges. -/
def LinkIsCycle (T : Finset Triangle) (v : Space) : Prop :=
  (∀ w ∈ linkVerts T v, ((linkEdges T v).filter fun e => w ∈ e).card = 2) ∧
    ∀ a ∈ linkVerts T v, ∀ b ∈ linkVerts T v,
      Relation.ReflTransGen
        (fun x y => x ≠ y ∧ ∃ e ∈ linkEdges T v, x ∈ e ∧ y ∈ e) a b

/-- A closed polyhedral surface: nondegenerate triangles, proper intersections,
every edge in exactly two triangles, and Euler characteristic two. -/
def IsClosedPolyhedron (T : Finset Triangle) : Prop :=
  T.Nonempty ∧
    (∀ t ∈ T, Nondegenerate t) ∧
    (∀ t ∈ T, ∀ u ∈ T, ProperIntersection t u) ∧
    (∀ e ∈ edges T, (T.filter fun t => e ∈ triEdges t).card = 2) ∧
    (∀ v ∈ vertices T, LinkIsCycle T v) ∧
    (vertices T).card + T.card = (edges T).card + 2

/-- A simple closed polygonal curve through the listed vertices, in cyclic order. -/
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

/-- The boundary cycle of a polygonal curve. -/
def PolygonBoundary (pts : List Plane) : Set Plane :=
  {x | ∃ i : ℕ, i < pts.length ∧
      x ∈ Seg (pts.getD i 0) (pts.getD ((i + 1) % pts.length) 0)}

/-- `Q` is the simple polygon bounded by the cycle `pts`. -/
def IsSimplePolygon (pts : List Plane) (Q : Set Plane) : Prop :=
  IsSimpleClosedPolygonal pts ∧
    IsCompact Q ∧ IsConnected Q ∧
    frontier Q = PolygonBoundary pts ∧
    Q = closure (interior Q)

/-- A general unfolding is a continuous flattening of the surface onto a simple polygon,
isometric on each triangle, and injective on the interior of the polygon. -/
def IsGeneralUnfolding (T : Finset Triangle) (pts : List Plane) (Q : Set Plane)
    (ψ : Plane → Space) : Prop :=
  IsSimplePolygon pts Q ∧
    ContinuousOn ψ Q ∧
    Set.MapsTo ψ Q (Surface T) ∧
    ψ '' Q = Surface T ∧
    Set.InjOn ψ (interior Q) ∧
    Disjoint (ψ '' interior Q) (ψ '' frontier Q) ∧
    ∀ t ∈ T, ∀ x ∈ Q, ∀ y ∈ Q,
      Seg x y ⊆ Q →
      (∀ z ∈ Seg x y, ψ z ∈ triSet t) →
        dist x y = dist (ψ x) (ψ y)

/-- The polyhedron has a general unfolding. -/
def HasGeneralUnfolding (T : Finset Triangle) : Prop :=
  ∃ (pts : List Plane) (Q : Set Plane) (ψ : Plane → Space),
    IsGeneralUnfolding T pts Q ψ

/-- The left endpoint lies on its segment. -/
@[category test, AMS 52]
theorem left_mem_seg {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) : a ∈ Seg a b :=
  ⟨0, by norm_num, by norm_num, by simp⟩

/-- The right endpoint lies on its segment. -/
@[category test, AMS 52]
theorem right_mem_seg {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) : b ∈ Seg a b :=
  ⟨1, by norm_num, by norm_num, by simp⟩

/-- A triangle is contained in the surface of any triangulation that contains it. -/
@[category test, AMS 52]
theorem triSet_subset_surface {T : Finset Triangle} {t : Triangle} (ht : t ∈ T) :
    triSet t ⊆ Surface T :=
  Set.subset_iUnion₂ (s := fun t (_ : t ∈ T) => triSet t) t ht

/-- Proper intersection is symmetric on equal triangles. -/
@[category test, AMS 52]
theorem properIntersection_self (t : Triangle) : ProperIntersection t t :=
  Or.inl rfl

/--
**General unfoldings of nonconvex polyhedra.**

Can every closed polyhedron be cut along its surface and unfolded into one piece
in the plane without overlap?
-/
@[category research open, question, AMS 52]
theorem general_unfoldings_nonconvex_polyhedra :
    ∀ T : Finset Triangle, IsClosedPolyhedron T → HasGeneralUnfolding T := by
  sorry

end GeneralUnfoldingsNonconvexPolyhedra
