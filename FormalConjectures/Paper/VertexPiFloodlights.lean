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
# Vertex π-floodlights

How many inward-facing π-floodlights, placed at vertices with at most one per vertex,
are always sufficient to illuminate any polygon of n vertices?

The worst-case number is between (9/14)n - O(1) (Speckmann and Tóth) and (2/3)n - 1
(Speckmann and Tóth). The exact value remains open.

*References:*
* [TOPP 23](https://topp.openproblem.net/p23), Vertex π-Floodlights.
-/

@[expose] public section

namespace VertexPiFloodlights

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The closed segment joining two points. -/
def Seg (a b : Plane) : Set Plane :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • a + t • b}

/-- Twice the signed area of the triangle `a b c`. -/
def cross (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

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

/-- The boundary of the polygonal cycle. -/
def PolygonBoundary (pts : List Plane) : Set Plane :=
  {x | ∃ i : ℕ, i < pts.length ∧
      x ∈ Seg (pts.getD i 0) (pts.getD ((i + 1) % pts.length) 0)}

/-- The simple polygon bounded by `pts`. -/
def IsSimplePolygon (pts : List Plane) (Q : Set Plane) : Prop :=
  IsSimpleClosedPolygonal pts ∧
    IsCompact Q ∧ IsConnected Q ∧
    frontier Q = PolygonBoundary pts ∧
    Q = closure (interior Q)

/-- The polygon is oriented counterclockwise. -/
def Counterclockwise (pts : List Plane) : Prop :=
  0 < ∑ i ∈ Finset.range pts.length,
    let a := pts.getD i 0
    let b := pts.getD ((i + 1) % pts.length) 0
    a 0 * b 1 - b 0 * a 1

/-- The vertex at index `i`. -/
def vertex (pts : List Plane) (i : ℕ) : Plane :=
  pts.getD (i % pts.length) 0

def NoFlatVertex (pts : List Plane) : Prop :=
  ∀ i : ℕ, i < pts.length →
    cross (vertex pts (i + pts.length - 1)) (vertex pts i) (vertex pts (i + 1)) ≠ 0

/-- A vertex is convex when the boundary turns left in counterclockwise order. -/
def IsConvexVertex (pts : List Plane) (i : ℕ) : Prop :=
  0 < cross (vertex pts (i + pts.length - 1)) (vertex pts i) (vertex pts (i + 1))

/-- A vertex is reflex when the boundary turns right in counterclockwise order. -/
def IsReflexVertex (pts : List Plane) (i : ℕ) : Prop :=
  cross (vertex pts (i + pts.length - 1)) (vertex pts i) (vertex pts (i + 1)) < 0

/-- The closed half-plane through `v` determined by a nonzero normal `n`. -/
def HalfPlane (v n : Plane) : Set Plane :=
  {x | 0 ≤ inner ℝ n (x - v)}

/-- The interior cone at a convex vertex, locally: points near the vertex on the inner side of both incident edges. -/
def InInteriorCone (pts : List Plane) (i : ℕ) (x : Plane) : Prop :=
  let prev := vertex pts (i + pts.length - 1)
  let v := vertex pts i
  let next := vertex pts (i + 1)
  0 ≤ cross prev v x ∧ 0 ≤ cross v next x

/-- An inward-facing π-floodlight at vertex `i`. -/
def IsInwardFloodlight (pts : List Plane) (Q : Set Plane) (i : ℕ) (n : Plane) : Prop :=
  n ≠ 0 ∧
    (IsConvexVertex pts i →
      ∀ x, InInteriorCone pts i x → x ∈ HalfPlane (vertex pts i) n) ∧
    (IsReflexVertex pts i →
      ∃ ε > 0, Metric.ball (vertex pts i) ε ∩ HalfPlane (vertex pts i) n ⊆ Q)

/-- A point of the polygon is illuminated by a floodlight when the segment to the vertex stays
inside the polygon and the point lies in the floodlight half-plane. -/
def IlluminatedBy (Q : Set Plane) (v n x : Plane) : Prop :=
  Seg v x ⊆ Q ∧ x ∈ HalfPlane v n

/-- A choice of floodlights, at most one per vertex, illuminates the polygon. -/
def Illuminates (pts : List Plane) (Q : Set Plane) (lights : Finset ℕ)
    (normal : ℕ → Plane) : Prop :=
  (∀ i ∈ lights, i < pts.length ∧ IsInwardFloodlight pts Q i (normal i)) ∧
    ∀ x ∈ Q, ∃ i ∈ lights, IlluminatedBy Q (vertex pts i) (normal i) x

/-- `k` inward π-floodlights suffice for every simple polygon with `n` vertices. -/
def Sufficient (n k : ℕ) : Prop :=
  ∀ (pts : List Plane) (Q : Set Plane),
    pts.length = n → IsSimplePolygon pts Q → Counterclockwise pts → NoFlatVertex pts →
      ∃ (lights : Finset ℕ) (normal : ℕ → Plane),
        lights.card ≤ k ∧ Illuminates pts Q lights normal

/-- The smallest number of inward π-floodlights that suffices for every polygon of `n` vertices. -/
noncomputable def vertex_pi_floodlights.answer (n : ℕ) : ℕ := sorry

/--
**Vertex π-floodlights.**

How many inward-facing π-floodlights are always sufficient to illuminate any polygon
of `n` vertices, with at most one floodlight at each vertex?
-/
@[category research open, question value, AMS 52]
theorem vertex_pi_floodlights (n : ℕ) (hn : 3 ≤ n) :
    IsLeast {k : ℕ | Sufficient n k} (vertex_pi_floodlights.answer n) := by
  sorry

/-- The left endpoint lies on its segment. -/
@[category test, AMS 52]
theorem left_mem_seg (a b : Plane) : a ∈ Seg a b :=
  ⟨0, by norm_num, by norm_num, by simp⟩

/-- The right endpoint lies on its segment. -/
@[category test, AMS 52]
theorem right_mem_seg (a b : Plane) : b ∈ Seg a b :=
  ⟨1, by norm_num, by norm_num, by simp⟩

/-- A vertex lies in every half-plane through it. -/
@[category test, AMS 52]
theorem vertex_mem_halfPlane (v n : Plane) : v ∈ HalfPlane v n := by
  simp [HalfPlane]

/-- A segment is symmetric in its endpoints. -/
@[category test, AMS 52]
theorem seg_comm (a b : Plane) : Seg a b = Seg b a := by
  ext x
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    module
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    module

end VertexPiFloodlights
