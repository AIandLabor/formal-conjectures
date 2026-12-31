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
# Zipper unfoldings of convex polyhedra

A zipper unfolding cuts a convex polyhedron open along a single path that visits every
vertex, and flattens the cut surface to a non-overlapping polygon in the plane. The path
need not follow edges of the polyhedron.

It is open whether every convex polyhedron has a zipper unfolding.

*References:*
* [DDL+10] E. D. Demaine, M. L. Demaine, A. Lubiw, et al. (2010).
* [TOPP 77](https://topp.openproblem.net/p77), Zipper Unfoldings of Convex Polyhedra.
-/

@[expose] public section

namespace ZipperUnfoldingsConvexPolyhedra

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `p` is a vertex of the convex hull of `V`. -/
def IsExtreme (V : Finset Space) (p : Space) : Prop :=
  p ∈ V ∧ p ∉ convexHull ℝ ((V.erase p : Finset Space) : Set Space)

/-- A face of the convex hull of `V`: the vertices lying on a supporting plane. -/
def IsFace (V : Finset Space) (f : Finset Space) : Prop :=
  f ⊆ V ∧ 3 ≤ f.card ∧
    ∃ (n : Space) (c : ℝ), n ≠ 0 ∧
      (∀ p ∈ V, inner ℝ n p ≤ c) ∧
      (∀ p ∈ V, p ∈ f ↔ inner ℝ n p = c) ∧
      (∀ p ∈ f, IsExtreme V p)

/-- A convex polyhedron, recorded by its vertices, is full-dimensional. -/
def IsConvexPolyhedron (V : Finset Space) : Prop :=
  4 ≤ V.card ∧ (∀ p ∈ V, IsExtreme V p) ∧
    ¬ ∃ (n : Space) (c : ℝ), n ≠ 0 ∧ ∀ p ∈ V, inner ℝ n p = c

/-- The boundary surface of the convex hull of `V`. -/
def Surface (V : Finset Space) : Set Space :=
  frontier (convexHull ℝ (V : Set Space))

/-- The closed segment joining `a` and `b`. -/
def Seg {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) : Set E :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • a + t • b}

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
        Seg a b ∩ Seg c d ⊆ {a, b, c, d} ∧
          ((Seg a b ∩ Seg c d).Nonempty)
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

/-- A continuous flattening of the cut surface onto a simple polygon.
The map is a local isometry on each face, injective on the interior of the polygon,
and its boundary image is a single path through every vertex. -/
def IsZipperFlattening (V : Finset Space) (pts : List Plane) (Q : Set Plane)
    (ψ : Plane → Space) : Prop :=
  IsSimplePolygon pts Q ∧
    ContinuousOn ψ Q ∧
    Set.MapsTo ψ Q (Surface V) ∧
    ψ '' Q = Surface V ∧
    Set.InjOn ψ (interior Q) ∧
    (∀ f : Finset Space, IsFace V f →
      ∀ x ∈ Q, ∀ y ∈ Q,
        Seg x y ⊆ Q →
        (∀ z ∈ Seg x y, ψ z ∈ convexHull ℝ (f : Set Space)) →
          dist x y = dist (ψ x) (ψ y)) ∧
    (∃ γ : ℝ → Space,
      ContinuousOn γ (Set.Icc 0 1) ∧
      Set.InjOn γ (Set.Icc 0 1) ∧
      γ '' Set.Icc 0 1 = ψ '' frontier Q ∧
      (∀ v ∈ V, IsExtreme V v → v ∈ γ '' Set.Icc 0 1) ∧
      γ 0 ∈ V ∧ γ 1 ∈ V ∧
      IsExtreme V (γ 0) ∧ IsExtreme V (γ 1) ∧
      Disjoint (ψ '' interior Q) (ψ '' frontier Q) ∧
      (∃ cuts : List ℝ,
        cuts ≠ [] ∧ cuts.head? = some 0 ∧ cuts.getLast? = some 1 ∧
        cuts.Pairwise (· < ·) ∧
        ∀ i : ℕ, i + 1 < cuts.length →
          ∀ t : ℝ, cuts.getD i 0 ≤ t → t ≤ cuts.getD (i + 1) 0 →
            γ t ∈ Seg (γ (cuts.getD i 0)) (γ (cuts.getD (i + 1) 0))))

/-- The polyhedron has a zipper unfolding. -/
def HasZipperUnfolding (V : Finset Space) : Prop :=
  ∃ (pts : List Plane) (Q : Set Plane) (ψ : Plane → Space),
    IsZipperFlattening V pts Q ψ

/-- A point lies on the segment joining it to itself only in degenerate cases, so a
nondegenerate segment has two distinct endpoints. -/
@[category test, AMS 52]
theorem seg_self (a : Space) : a ∈ Seg a a :=
  ⟨0, by norm_num, by norm_num, by simp⟩

/-- The left endpoint lies on its segment. -/
@[category test, AMS 52]
theorem left_mem_seg {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) : a ∈ Seg a b :=
  ⟨0, by norm_num, by norm_num, by simp⟩

/-- The right endpoint lies on its segment. -/
@[category test, AMS 52]
theorem right_mem_seg {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) : b ∈ Seg a b :=
  ⟨1, by norm_num, by norm_num, by simp⟩

/-- A vertex is extreme in a singleton. -/
@[category test, AMS 52]
theorem isExtreme_singleton (p : Space) : IsExtreme {p} p := by
  simp [IsExtreme]

/--
**Zipper unfoldings of convex polyhedra.**

Does every convex polyhedron have a zipper unfolding?
-/
@[category research open, question, AMS 52]
theorem zipper_unfoldings_convex_polyhedra :
    ∀ V : Finset Space, IsConvexPolyhedron V → HasZipperUnfolding V := by
  sorry

end ZipperUnfoldingsConvexPolyhedra
