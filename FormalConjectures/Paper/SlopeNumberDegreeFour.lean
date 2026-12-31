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
# Slope numbers of graphs of maximum degree four

The slope number of a graph is the minimum number of distinct edge slopes in a straight-line
drawing in which no edge passes through a non-incident vertex.

Graphs of maximum degree three have slope number at most four, while there are graphs of
maximum degree five with arbitrarily large slope number. It is open whether graphs of maximum
degree four have bounded slope number.

*References:*
* J. Pach and M. Sharir, *Combinatorial geometry and its algorithmic applications: the Alcala
  lectures*, 2009.
* Wikipedia, *Slope number*, https://en.wikipedia.org/wiki/Slope_number.
-/

@[expose] public section

open SimpleGraph

namespace SlopeNumberDegreeFour

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The determinant of two plane vectors. It vanishes exactly when the vectors are parallel. -/
def det (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- A straight-line drawing: distinct points, and no edge passes through a non-incident vertex. -/
def IsStraightLineDrawing {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Plane) : Prop :=
  Function.Injective p ∧
    ∀ a b v, G.Adj a b → p v ∈ segment ℝ (p a) (p b) → v = a ∨ v = b

/-- The drawing uses at most `k` slopes: every edge is parallel to one of `k` directions. -/
def UsesAtMostSlopes {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Plane) (k : ℕ) : Prop :=
  ∃ d : Fin k → Plane, (∀ i, d i ≠ 0) ∧
    ∀ a b, G.Adj a b → ∃ i, det (p b - p a) (d i) = 0

/-- `G` has slope number at most `k`. -/
def SlopeNumberAtMost {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ p : Fin n → Plane, IsStraightLineDrawing G p ∧ UsesAtMostSlopes G p k

/-- Maximum degree at most four. -/
def MaxDegreeAtMostFour {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v, (G.neighborSet v).ncard ≤ 4

/--
**Slope number of degree-four graphs.**

Is there a constant `C` such that every graph of maximum degree at most four has slope number
at most `C`?
-/
@[category research open, question, AMS 5 52]
theorem slope_number_degree_four :
    ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      MaxDegreeAtMostFour G → SlopeNumberAtMost G C := by
  sorry

/-- The empty graph has maximum degree at most four. -/
@[category test, AMS 5]
theorem bot_maxDegreeAtMostFour (n : ℕ) : MaxDegreeAtMostFour (⊥ : SimpleGraph (Fin n)) := by
  intro v
  simp [SimpleGraph.neighborSet]

/-- A graph with no edges can be drawn with no slopes. -/
@[category test, AMS 5 52]
theorem bot_slopeNumberAtMost_zero (n : ℕ) : SlopeNumberAtMost (⊥ : SimpleGraph (Fin n)) 0 := by
  refine ⟨fun i => EuclideanSpace.single 0 (i.1 : ℝ), ⟨?_, ?_⟩, ⟨Fin.elim0, ?_, ?_⟩⟩
  · intro i j h
    have : (i.1 : ℝ) = j.1 := by
      simpa using congrArg (fun x : Plane => x 0) h
    exact Fin.ext (Nat.cast_injective this)
  · intro a b v hab
    exact hab.elim
  · intro i
    exact Fin.elim0 i
  · intro a b hab
    exact hab.elim

/-- The determinant is alternating. -/
@[category test, AMS 52]
theorem det_swap (u v : Plane) : det u v = - det v u := by
  simp [det]
  ring

/-- A vector is parallel to itself. -/
@[category test, AMS 52]
theorem det_self (u : Plane) : det u u = 0 := by
  simp [det]
  ring

end SlopeNumberDegreeFour
