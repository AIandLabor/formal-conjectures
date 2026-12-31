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
# Vertex-unfoldings of convex polyhedra

A vertex-unfolding cuts a polyhedron along edges, but may leave faces joined only at a
shared vertex, and asks for a connected flat unfolding with no overlap.

Demaine, Eppstein, Erickson, Hart and O'Rourke asked whether every convex polyhedron has a
vertex-unfolding. Simplicial polyhedra do. The general convex case is open.

*References:*
* [DEE+02] E. D. Demaine, D. Eppstein, J. Erickson, G. W. Hart and J. O'Rourke (2002).
  Vertex-unfolding of simplicial manifolds. SoCG, pp. 237--243.
* [TOPP 42](https://topp.openproblem.net/p42), Vertex-Unfolding Polyhedra.
*-/

@[expose] public section

namespace VertexUnfoldingPolyhedra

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

/-- The faces of the convex hull of `V`. -/
def faces (V : Finset Space) : Set (Finset Space) :=
  {f | IsFace V f}

/-- A convex polyhedron, recorded by its vertices, is full-dimensional. -/
def IsConvexPolyhedron (V : Finset Space) : Prop :=
  4 ≤ V.card ∧ (∀ p ∈ V, IsExtreme V p) ∧
    ¬ ∃ (n : Space) (c : ℝ), n ≠ 0 ∧ ∀ p ∈ V, inner ℝ n p = c

/-- A placement of the faces in the plane, one rigid motion per face. -/
def IsRigidPlacement (V : Finset Space) (pos : Finset Space → Space → Plane) : Prop :=
  ∀ f ∈ faces V, ∀ a ∈ f, ∀ b ∈ f, dist (pos f a) (pos f b) = dist a b

/-- Two faces are joined at a vertex in the unfolding when they share that vertex and
their placements agree there. -/
def Joined (pos : Finset Space → Space → Plane) (f g : Finset Space) : Prop :=
  f ≠ g ∧ ∃ p ∈ f ∩ g, pos f p = pos g p

/-- The placed faces are connected through shared vertices. -/
def ConnectedPlacement (V : Finset Space) (pos : Finset Space → Space → Plane) : Prop :=
  ∀ f ∈ faces V, ∀ g ∈ faces V,
    Relation.ReflTransGen (Joined pos) f g

/-- Distinct placed faces have disjoint interiors. -/
def NonOverlapping (V : Finset Space) (pos : Finset Space → Space → Plane) : Prop :=
  ∀ f ∈ faces V, ∀ g ∈ faces V, f ≠ g →
    Disjoint (interior (convexHull ℝ (pos f '' (f : Set Space))))
      (interior (convexHull ℝ (pos g '' (g : Set Space))))

/-- A vertex-unfolding is a rigid placement that stays connected at vertices and does not overlap. -/
def HasVertexUnfolding (V : Finset Space) : Prop :=
  ∃ pos : Finset Space → Space → Plane,
    IsRigidPlacement V pos ∧ ConnectedPlacement V pos ∧ NonOverlapping V pos

/-- A vertex is extreme in a singleton. -/
@[category test, AMS 52]
theorem isExtreme_singleton (p : Space) : IsExtreme {p} p := by
  simp [IsExtreme]

/-- Joining of faces is symmetric. -/
@[category test, AMS 52]
theorem joined_comm {pos : Finset Space → Space → Plane} {f g : Finset Space} :
    Joined pos f g ↔ Joined pos g f := by
  constructor
  · rintro ⟨hne, p, hp, heq⟩
    exact ⟨hne.symm, p, by simpa [Finset.inter_comm] using hp, heq.symm⟩
  · rintro ⟨hne, p, hp, heq⟩
    exact ⟨hne.symm, p, by simpa [Finset.inter_comm] using hp, heq.symm⟩

/-- A face is joined to itself along the reflexive closure. -/
@[category test, AMS 52]
theorem connected_refl (pos : Finset Space → Space → Plane) (f : Finset Space) :
    Relation.ReflTransGen (Joined pos) f f :=
  Relation.ReflTransGen.refl

/-- Distinct faces are not joined unless they share a vertex with matching placement. -/
@[category test, AMS 52]
theorem not_joined_of_disjoint {pos : Finset Space → Space → Plane} {f g : Finset Space}
    (h : Disjoint f g) : ¬ Joined pos f g := by
  rintro ⟨-, p, hp, -⟩
  exact Finset.disjoint_left.mp h (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2

/--
**Vertex-unfolding of convex polyhedra.**

Does every convex polyhedron in $\\mathbb{R}^3$ have a vertex-unfolding?
-/
@[category research open, question, AMS 52]
theorem vertex_unfolding_convex_polyhedra :
    ∀ V : Finset Space, IsConvexPolyhedron V → HasVertexUnfolding V := by
  sorry

end VertexUnfoldingPolyhedra
