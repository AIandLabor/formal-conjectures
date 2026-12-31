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
# The number of pointed pseudotriangulations

A pseudotriangulation of a planar point set partitions its convex hull into pseudotriangles.
A pointed pseudotriangulation is one in which, at every vertex, the incident edges lie in an
open half-plane through that vertex. These are exactly the pseudotriangulations with the
fewest edges.

Rote, Streinu and Santos asked whether every planar point set has at least as many pointed
pseudotriangulations as triangulations.

*References:*
* G. Rote, F. Santos and I. Streinu, *Pseudo-triangulations — a survey*,
  Contemporary Mathematics 453 (2008), 343–410.
* TOPP, Problem 40, *The Number of Pointed Pseudotriangulations*.
-/

@[expose] public section

namespace PointedPseudotriangulations

abbrev Point := EuclideanSpace ℝ (Fin 2)

def dot (a b : Point) : ℝ := a 0 * b 0 + a 1 * b 1

abbrev Edge (n : ℕ) := {e : Finset (Fin n) // e.card = 2}

def edgeSegment {n : ℕ} (p : Fin n → Point) (e : Edge n) : Set Point :=
  convexHull ℝ (p '' (e.1 : Set (Fin n)))

def EdgesCross {n : ℕ} (p : Fin n → Point) (e f : Edge n) : Prop :=
  e ≠ f ∧ ∃ x ∈ edgeSegment p e ∩ edgeSegment p f,
    x ∉ p '' ((e.1 ∩ f.1 : Finset (Fin n)) : Set (Fin n))

def Noncrossing {n : ℕ} (p : Fin n → Point) (E : Set (Edge n)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, ¬ EdgesCross p e f

/-- A triangulation is a maximal noncrossing set of edges. -/
def IsTriangulation {n : ℕ} (p : Fin n → Point) (E : Set (Edge n)) : Prop :=
  Noncrossing p E ∧ ∀ e : Edge n, e ∉ E → ∃ f ∈ E, EdgesCross p e f

/-- The neighbours of `i` along edges in `E`. -/
def Neighbours {n : ℕ} (E : Set (Edge n)) (i : Fin n) : Set (Fin n) :=
  {j | j ≠ i ∧ ∃ e ∈ E, i ∈ e.1 ∧ j ∈ e.1}

/-- A vertex is pointed when all of its incident edges lie in an open half-plane through it. -/
def PointedAt {n : ℕ} (p : Fin n → Point) (E : Set (Edge n)) (i : Fin n) : Prop :=
  ∃ v : Point, ∀ j ∈ Neighbours E i, 0 < dot (p j - p i) v

def AllPointed {n : ℕ} (p : Fin n → Point) (E : Set (Edge n)) : Prop :=
  ∀ i : Fin n, PointedAt p E i

/-- A pointed pseudotriangulation is a maximal pointed noncrossing edge set. -/
def IsPointedPseudotriangulation {n : ℕ} (p : Fin n → Point) (E : Set (Edge n)) : Prop :=
  Noncrossing p E ∧ AllPointed p E ∧
    ∀ e : Edge n, e ∉ E →
      (∃ f ∈ E, EdgesCross p e f) ∨ ¬ AllPointed p (insert e E)

noncomputable def triangulationCount {n : ℕ} (p : Fin n → Point) : ℕ :=
  {E : Set (Edge n) | IsTriangulation p E}.ncard

noncomputable def pointedCount {n : ℕ} (p : Fin n → Point) : ℕ :=
  {E : Set (Edge n) | IsPointedPseudotriangulation p E}.ncard

/--
**Pointed pseudotriangulations conjecture.**

Does every finite planar point set have at least as many pointed pseudotriangulations
as triangulations?
-/
@[category research open, question, AMS 52]
theorem pointed_pseudotriangulations_conjecture :
    ∀ n : ℕ, ∀ p : Fin n → Point, Function.Injective p →
      triangulationCount p ≤ pointedCount p := by
  sorry

/-- The zero vector has zero dot product with every vector. -/
@[category test, AMS 52]
theorem dot_zero (a : Point) : dot a 0 = 0 := by
  simp [dot]

/-- An edge does not cross itself. -/
@[category test, AMS 52]
theorem edgesCross_self {n : ℕ} (p : Fin n → Point) (e : Edge n) : ¬ EdgesCross p e e := by
  intro h
  exact h.1 rfl

/-- A vertex with no neighbours is pointed. -/
@[category test, AMS 52]
theorem pointedAt_of_no_neighbours {n : ℕ} (p : Fin n → Point) (E : Set (Edge n)) (i : Fin n)
    (h : Neighbours E i = ∅) : PointedAt p E i := by
  refine ⟨EuclideanSpace.single 0 1, ?_⟩
  intro j hj
  rw [h] at hj
  exact hj.elim

/-- A triangulation is noncrossing. -/
@[category test, AMS 52]
theorem triangulation_noncrossing {n : ℕ} {p : Fin n → Point} {E : Set (Edge n)}
    (h : IsTriangulation p E) : Noncrossing p E :=
  h.1

end PointedPseudotriangulations
