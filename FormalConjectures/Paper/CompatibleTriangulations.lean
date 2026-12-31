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
# Compatible triangulations

Two triangulations of planar point sets are compatible when they have the same combinatorial
structure: a bijection of the points carries the triangular faces of one onto those of the other.

Aichholzer, Aurenhammer, Hurtado and Krasser asked whether any two sets of `n` points in general
position with the same number of convex-hull vertices admit compatible triangulations.

*References:*
* O. Aichholzer, F. Aurenhammer, F. Hurtado and H. Krasser, *Towards compatible triangulations*,
  Theoretical Computer Science 296 (2003), 3–13.
* TOPP, Problem 38, *Compatible Triangulations*.
-/

@[expose] public section

namespace CompatibleTriangulations

abbrev Point := EuclideanSpace ℝ (Fin 2)

def orient (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Distinct points, no three of them collinear. -/
def GeneralPosition {n : ℕ} (p : Fin n → Point) : Prop :=
  Function.Injective p ∧
    ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0

/-- A point is a convex-hull vertex when it is not in the convex hull of the remaining points. -/
def IsHullVertex {n : ℕ} (p : Fin n → Point) (i : Fin n) : Prop :=
  p i ∉ convexHull ℝ (p '' {j | j ≠ i})

noncomputable def hullSize {n : ℕ} (p : Fin n → Point) : ℕ :=
  {i : Fin n | IsHullVertex p i}.ncard

/-- An unordered pair of indices, representing a straight edge. -/
abbrev Edge (n : ℕ) := {e : Finset (Fin n) // e.card = 2}

def edgeSegment {n : ℕ} (p : Fin n → Point) (e : Edge n) : Set Point :=
  convexHull ℝ (p '' (e.1 : Set (Fin n)))

/-- Two edges cross when their segments meet away from a shared endpoint. -/
def EdgesCross {n : ℕ} (p : Fin n → Point) (e f : Edge n) : Prop :=
  e ≠ f ∧ ∃ x ∈ edgeSegment p e ∩ edgeSegment p f,
    x ∉ p '' ((e.1 ∩ f.1 : Finset (Fin n)) : Set (Fin n))

def Noncrossing {n : ℕ} (p : Fin n → Point) (E : Set (Edge n)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, ¬ EdgesCross p e f

/-- A triangulation is a maximal noncrossing set of edges. -/
def IsTriangulation {n : ℕ} (p : Fin n → Point) (E : Set (Edge n)) : Prop :=
  Noncrossing p E ∧ ∀ e : Edge n, e ∉ E → ∃ f ∈ E, EdgesCross p e f

/-- The two edge sets are the same up to a relabelling of the points. -/
def Compatible {n : ℕ} (E F : Set (Edge n)) : Prop :=
  ∃ φ : Equiv.Perm (Fin n),
    ∀ e : Edge n, e ∈ E ↔ (⟨e.1.image φ, by rw [Finset.card_image_of_injective _ φ.injective]; exact e.2⟩ : Edge n) ∈ F

/--
**Compatible triangulations conjecture.**

Do any two sets of `n` points in general position, with the same number of convex-hull vertices,
have compatible triangulations?
-/
@[category research open, question, AMS 52]
theorem compatible_triangulations_conjecture :
    ∀ n : ℕ, 3 ≤ n →
      ∀ p q : Fin n → Point, GeneralPosition p → GeneralPosition q →
        hullSize p = hullSize q →
          ∃ E F : Set (Edge n), IsTriangulation p E ∧ IsTriangulation q F ∧ Compatible E F := by
  sorry

/-- The orientation determinant vanishes on repeated points. -/
@[category test, AMS 52]
theorem orient_self (a b : Point) : orient a b b = 0 := by
  simp [orient]
  ring

/-- An edge does not cross itself. -/
@[category test, AMS 52]
theorem edgesCross_self {n : ℕ} (p : Fin n → Point) (e : Edge n) : ¬ EdgesCross p e e := by
  intro h
  exact h.1 rfl

/-- Every edge set is compatible with itself, via the identity relabelling. -/
@[category test, AMS 52]
theorem compatible_self {n : ℕ} (E : Set (Edge n)) : Compatible E E := by
  refine ⟨Equiv.refl _, ?_⟩
  intro e
  simp

/-- A noncrossing edge set contains no crossing pair. -/
@[category test, AMS 52]
theorem noncrossing_no_cross {n : ℕ} {p : Fin n → Point} {E : Set (Edge n)}
    (h : Noncrossing p E) {e f : Edge n} (he : e ∈ E) (hf : f ∈ E) : ¬ EdgesCross p e f :=
  h e he f hf

end CompatibleTriangulations
