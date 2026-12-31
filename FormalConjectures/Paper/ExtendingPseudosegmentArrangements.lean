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
# TOPP Problem 34: extending pseudosegment arrangements by subdivision

How many intersections among an arrangement of pseudosegments must be added as vertices
so that the subdivided arrangement extends to a pseudoline arrangement?

Chan proved that O(n log n) added vertices always suffice, in the worst case over
arrangements of n pseudosegments. The exact worst-case number remains open.

*References:*
* [TOPP 34](https://topp.openproblem.net/p34), extending pseudosegment arrangements by subdivision.
-/

@[expose] public section

namespace PseudosegmentExtension

abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- A pseudosegment is a simple continuous curve, parametrized by the unit interval. -/
structure Pseudosegment where
  curve : Set.Icc (0 : ℝ) 1 → Pt
  continuous_curve : Continuous curve
  injective_curve : Function.Injective curve

/-- The image of a pseudosegment. -/
def Pseudosegment.image (s : Pseudosegment) : Set Pt := Set.range s.curve

/-- Two curves intersect in at most one point. -/
def IntersectAtMostOnce (A B : Set Pt) : Prop :=
  (A ∩ B).Subsingleton

/-- A finite arrangement of pseudosegments: every two intersect at most once. -/
def IsPseudosegmentArrangement {n : ℕ} (S : Fin n → Pseudosegment) : Prop :=
  ∀ i j, i ≠ j → IntersectAtMostOnce (S i).image (S j).image

/-- An intersection point of the arrangement. -/
def IsIntersection {n : ℕ} (S : Fin n → Pseudosegment) (p : Pt) : Prop :=
  ∃ i j, i ≠ j ∧ p ∈ (S i).image ∧ p ∈ (S j).image

/-- A pseudoline is a simple curve that tends to infinity in both directions. -/
structure Pseudoline where
  curve : ℝ → Pt
  continuous_curve : Continuous curve
  injective_curve : Function.Injective curve
  tends_pos : Filter.Tendsto (fun t => ‖curve t‖) Filter.atTop Filter.atTop
  tends_neg : Filter.Tendsto (fun t => ‖curve t‖) Filter.atBot Filter.atTop

def Pseudoline.image (l : Pseudoline) : Set Pt := Set.range l.curve

/-- A finite family of pseudolines, every two intersecting at most once. -/
def IsPseudolineArrangement {m : ℕ} (L : Fin m → Pseudoline) : Prop :=
  ∀ i j, i ≠ j → IntersectAtMostOnce (L i).image (L j).image

/-- The portion of pseudosegment `s` between parameters `a` and `b`. -/
def piece (s : Pseudosegment) (a b : Set.Icc (0 : ℝ) 1) : Set Pt :=
  s.curve '' {t | min a.1 b.1 ≤ t.1 ∧ t.1 ≤ max a.1 b.1}

/-- `V` is a valid set of added subdivision vertices: every point of `V` is an intersection. -/
def ValidCuts {n : ℕ} (S : Fin n → Pseudosegment) (V : Finset Pt) : Prop :=
  ∀ p ∈ V, IsIntersection S p

/-- After cutting at `V`, every resulting piece of every pseudosegment lies on one pseudoline
of some pseudoline arrangement. Pieces are the subcurves between consecutive cut points,
including the endpoints of the pseudosegment. -/
def ExtendsAfterCuts {n : ℕ} (S : Fin n → Pseudosegment) (V : Finset Pt) : Prop :=
  ∃ (m : ℕ) (L : Fin m → Pseudoline), IsPseudolineArrangement L ∧
    ∀ i : Fin n, ∀ a b : Set.Icc (0 : ℝ) 1,
      (a.1 = 0 ∨ (S i).curve a ∈ V) →
      (b.1 = 1 ∨ (S i).curve b ∈ V) →
      a.1 < b.1 →
      (∀ t : Set.Icc (0 : ℝ) 1, a.1 < t.1 → t.1 < b.1 → (S i).curve t ∉ V) →
      ∃ k, piece (S i) a b ⊆ (L k).image

/-- The least number of intersection points that must be added as vertices so that the
subdivided arrangement extends to a pseudoline arrangement. -/
noncomputable def minCuts {n : ℕ} (S : Fin n → Pseudosegment) : ℕ :=
  sInf {k | ∃ V : Finset Pt, ValidCuts S V ∧ V.card = k ∧ ExtendsAfterCuts S V}

/-- The worst-case number of added vertices over arrangements of `n` pseudosegments. -/
noncomputable def worstCuts (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Fin n → Pseudosegment, IsPseudosegmentArrangement S ∧ minCuts S = k}

noncomputable def extending_pseudosegment_arrangements.answer (n : ℕ) : ℕ := sorry

/--
**TOPP 34.**

How many intersections among an arrangement of `n` pseudosegments must be added as vertices,
in the worst case, to allow the subdivided arrangement to be extended to a pseudoline
arrangement?
-/
@[category research open, question value, AMS 52]
theorem extending_pseudosegment_arrangements (n : ℕ) :
    worstCuts n = extending_pseudosegment_arrangements.answer n := by
  sorry

/-- A subsingleton meets any set in at most one point. -/
@[category test, AMS 52]
theorem subsingleton_intersect {A B : Set Pt} (h : A.Subsingleton) :
    IntersectAtMostOnce A B :=
  h.anti Set.inter_subset_left

/-- An empty set of cuts is valid. -/
@[category test, AMS 52]
theorem empty_validCuts {n : ℕ} (S : Fin n → Pseudosegment) :
    ValidCuts S (∅ : Finset Pt) := by
  intro p hp
  simp at hp

/-- The empty arrangement is a pseudosegment arrangement. -/
@[category test, AMS 52]
theorem empty_arrangement : IsPseudosegmentArrangement (n := 0) (fun i => nomatch i) := by
  intro i
  exact nomatch i

/-- A set meets itself in at most one point exactly when it is a subsingleton. -/
@[category test, AMS 52]
theorem inter_self_subsingleton {A : Set Pt} :
    IntersectAtMostOnce A A ↔ A.Subsingleton := by
  simp [IntersectAtMostOnce]

end PseudosegmentExtension
