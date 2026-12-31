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
# Trapping light rays with segment mirrors

A finite collection of two-sided segment mirrors is placed in the plane. The mirrors are open
segments, and they are disjoint even after their endpoints are included. A light ray from a point
source travels in a straight line and reflects off a mirror with equal angles. The ray is trapped
when it never reaches a point strictly outside the convex hull of the mirrors.

O'Rourke and Petrovici asked whether some finite collection of such mirrors can trap every ray
leaving one point source. They conjectured that no such collection exists. The question is open.

*References:*
* [OP01] J. O'Rourke and O. Petrovici, Narrowing light rays with mirrors, 2001.
* [TOPP 31](https://topp.openproblem.net/p31), Trapping Light Rays with Segment Mirrors.
-/

@[expose] public section

open Set

namespace TrappingLightSegmentMirrors

abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- A segment mirror, recorded by its endpoints. -/
abbrev Mirror := Point × Point

/-- The dot product of two plane vectors. -/
def dot2 (a b : Point) : ℝ := a 0 * b 0 + a 1 * b 1

/-- Reflection of the direction `u` across the line of direction `d`. -/
noncomputable def reflect (d u : Point) : Point :=
  (2 * dot2 u d / dot2 d d) • d - u

/-- The open mirror segment. -/
def openMirror (m : Mirror) : Set Point := openSegment ℝ m.1 m.2

/-- The closed mirror segment. -/
def closedMirror (m : Mirror) : Set Point := segment ℝ m.1 m.2

/-- Endpoints of all mirrors. -/
def endpoints (M : Finset Mirror) : Set Point :=
  {p | ∃ m ∈ M, p = m.1 ∨ p = m.2}

/-- The mirrors are nondegenerate, and their closed segments are pairwise disjoint. -/
def DisjointMirrors (M : Finset Mirror) : Prop :=
  (∀ m ∈ M, m.1 ≠ m.2) ∧
    ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → Disjoint (closedMirror m) (closedMirror m')

/-- The source is not on any mirror, including endpoints. -/
def SourceOffMirrors (M : Finset Mirror) (s : Point) : Prop :=
  ∀ m ∈ M, s ∉ closedMirror m

/-- `p` is the first point at which the ray from `x` in direction `u` meets the interior of a
mirror, and the ray is not parallel to that mirror. -/
def FirstHit (M : Finset Mirror) (x u p : Point) (m : Mirror) : Prop :=
  m ∈ M ∧ p ∈ openMirror m ∧
    (∃ t : ℝ, 0 < t ∧ p = x + t • u) ∧
    (dot2 u (m.2 - m.1) ^ 2 ≠ dot2 u u * dot2 (m.2 - m.1) (m.2 - m.1)) ∧
    ∀ m' ∈ M, ∀ q ∈ openMirror m', ∀ t : ℝ, 0 < t → q = x + t • u →
      dist x p ≤ dist x q

/-- The forward ray from `x` in direction `u` meets no mirror interior. -/
def NoHit (M : Finset Mirror) (x u : Point) : Prop :=
  ∀ m ∈ M, ∀ q ∈ openMirror m, ∀ t : ℝ, 0 < t → q ≠ x + t • u

/-- The forward ray from `x` in direction `u` travels along a mirror for a positive length. -/
def RidesMirror (M : Finset Mirror) (x u : Point) : Prop :=
  ∃ m ∈ M, ∃ t : ℝ, 0 < t ∧ x + t • u ∈ openMirror m ∧
    dot2 u (m.2 - m.1) ^ 2 = dot2 u u * dot2 (m.2 - m.1) (m.2 - m.1)

/-- A trajectory of the ray leaving `s` in direction `u`. The points `x i` are the source and the
reflection points, and `d i` is the direction after the `i`-th point. The trajectory either
reflects forever, or stops at a last point from which the ray meets no further mirror. -/
def IsTrajectory (M : Finset Mirror) (s u : Point) (x d : ℕ → Point) (stop : ℕ) : Prop :=
  x 0 = s ∧ d 0 = u ∧
    (NoHit M (x stop) (d stop) ∨ RidesMirror M (x stop) (d stop)) ∧
    ∀ i, i < stop →
      ∃ m, FirstHit M (x i) (d i) (x (i + 1)) m ∧
        d (i + 1) = reflect (m.2 - m.1) (d i)

/-- Every point of the trajectory, including the outgoing ray after the last reflection if the
trajectory stops, lies in the convex hull of the mirror endpoints. A ray that rides along a mirror
is treated as trapped from that point on. -/
def TrajectoryInHull (M : Finset Mirror) (x d : ℕ → Point) (stop : ℕ) : Prop :=
  (∀ i, i ≤ stop → x i ∈ convexHull ℝ (endpoints M)) ∧
    (∀ i, i < stop → segment ℝ (x i) (x (i + 1)) ⊆ convexHull ℝ (endpoints M)) ∧
    (NoHit M (x stop) (d stop) →
      RidesMirror M (x stop) (d stop) ∨
        ∀ t : ℝ, 0 ≤ t → x stop + t • d stop ∈ convexHull ℝ (endpoints M))

/-- A trajectory that reflects forever. -/
def IsInfiniteTrajectory (M : Finset Mirror) (s u : Point) (x d : ℕ → Point) : Prop :=
  x 0 = s ∧ d 0 = u ∧
    ∀ i, ∃ m, FirstHit M (x i) (d i) (x (i + 1)) m ∧
      d (i + 1) = reflect (m.2 - m.1) (d i)

/-- Every reflection point and every segment between consecutive points lies in the hull. -/
def InfiniteInHull (M : Finset Mirror) (x : ℕ → Point) : Prop :=
  (∀ i, x i ∈ convexHull ℝ (endpoints M)) ∧
    ∀ i, segment ℝ (x i) (x (i + 1)) ⊆ convexHull ℝ (endpoints M)

/-- Every ray leaving the source is trapped: it either reflects forever inside the convex hull,
or it stops only when the outgoing ray stays in the hull or rides along a mirror. -/
def TrapsAllLight (M : Finset Mirror) (s : Point) : Prop :=
  ∀ u : Point, u ≠ 0 →
    (∃ x d : ℕ → Point, IsInfiniteTrajectory M s u x d ∧ InfiniteInHull M x) ∨
    (∃ (x d : ℕ → Point) (stop : ℕ),
      IsTrajectory M s u x d stop ∧ TrajectoryInHull M x d stop)

/--
**Trapping light rays with segment mirrors.**

Is there a finite collection of disjoint two-sided segment mirrors, and a point source, such that
every light ray from the source is trapped?
-/
@[category research open, question, AMS 51 78]
theorem trapping_light_segment_mirrors :
    ∃ (M : Finset Mirror) (s : Point),
      M.Nonempty ∧ DisjointMirrors M ∧ SourceOffMirrors M s ∧
        s ∈ convexHull ℝ (endpoints M) ∧ TrapsAllLight M s := by
  sorry

/-- Reflection across a line fixes a direction parallel to that line, up to the formula. -/
@[category test, AMS 51]
theorem reflect_parallel (d : Point) (hd : dot2 d d ≠ 0) :
    reflect d d = d := by
  unfold reflect
  have : 2 * dot2 d d / dot2 d d = 2 := by
    field_simp
  rw [this]
  module

/-- The zero direction reflects to zero. -/
@[category test, AMS 51]
theorem reflect_zero (d : Point) : reflect d 0 = 0 := by
  simp [reflect, dot2]

/-- A point of an open segment lies on the corresponding closed segment. -/
@[category test, AMS 51]
theorem openMirror_subset_closed (m : Mirror) : openMirror m ⊆ closedMirror m :=
  openSegment_subset_segment ℝ m.1 m.2

/-- The empty collection has no endpoints. -/
@[category test, AMS 51]
theorem endpoints_empty : endpoints ∅ = ∅ := by
  ext p
  simp [endpoints]

end TrappingLightSegmentMirrors
