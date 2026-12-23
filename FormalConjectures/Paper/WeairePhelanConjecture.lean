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
# The Weaire–Phelan conjecture

Kelvin asked for a partition of Euclidean 3-space into equal-volume cells with the least interfacial
area. The Weaire–Phelan structure is the best known such foam. Whether it is optimal among all
equal-volume partitions remains open. The 2026 proofs of Hales–Song and Cesaroni–Novaga settle only
the restricted parallelohedron problem.

*References:*
* D. Weaire and R. Phelan, *A counter-example to Kelvin's conjecture on minimal surfaces*,
  Phil. Mag. Lett. 69 (1994), 107–110.
* Wikipedia, *Weaire–Phelan structure*, https://en.wikipedia.org/wiki/Weaire%E2%80%93Phelan_structure.
* T. Hales and L. Song, *The truncated octahedral conjecture*, arXiv:2609.00997, 2026.
-/

@[expose] public section

namespace WeairePhelanConjecture

open MeasureTheory Filter Metric
open scoped ENNReal

/-- Euclidean 3-space. -/
abbrev R3 := Fin 3 → ℝ

/-- An equal-volume partition of space into measurable cells. -/
def IsEqualVolumePartition (cells : Set (Set R3)) : Prop :=
  (∀ C ∈ cells, MeasurableSet C ∧ volume C < ∞) ∧
    (∃ v : ℝ≥0∞, 0 < v ∧ ∀ C ∈ cells, volume C = v) ∧
      (∀ C ∈ cells, ∀ D ∈ cells, C ≠ D → volume (C ∩ D) = 0) ∧
        volume (⋃₀ cells)ᶜ = 0

/-- The interfacial set is the union of the cell boundaries. -/
def interfaces (cells : Set (Set R3)) : Set R3 :=
  {x | ∃ C ∈ cells, x ∈ frontier C}

/-- Interfacial area density, the limiting Hausdorff area per unit volume. -/
noncomputable def averageSurfaceArea (cells : Set (Set R3)) : ℝ :=
  limsup (fun R : ℝ =>
    (Measure.hausdorffMeasure 2 (interfaces cells ∩ closedBall (0 : R3) R)).toReal /
      (volume (closedBall (0 : R3) R)).toReal) atTop

/-- The eight A15 sites in the cubic unit cell. -/
noncomputable def a15CellSites : Finset R3 :=
  { ![0, 0, 0], ![1 / 2, 1 / 2, 1 / 2],
    ![1 / 4, 0, 1 / 2], ![3 / 4, 0, 1 / 2],
    ![0, 1 / 2, 1 / 4], ![0, 1 / 2, 3 / 4],
    ![1 / 2, 1 / 4, 0], ![1 / 2, 3 / 4, 0] }

/-- The A15 lattice: integer translates of the cubic cell sites. -/
def a15Lattice : Set R3 :=
  {x | ∃ p ∈ a15CellSites, ∃ z : Fin 3 → ℤ, ∀ i, x i = p i + z i}

/-- The Voronoi cell of an A15 site. These cells form the polyhedral Weaire–Phelan honeycomb. -/
def voronoiCell (p : R3) : Set R3 :=
  {x | ∀ q ∈ a15Lattice, dist x p ≤ dist x q}

/-- Mean curvature of a graph `z = f(x,y)` in coordinates adapted to a coordinate plane. -/
noncomputable def graphMeanCurvature (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  let fx := deriv (fun t => f t y) x
  let fy := deriv (fun t => f x t) y
  let fxx := deriv (fun t => deriv (fun s => f s y) t) x
  let fyy := deriv (fun t => deriv (fun s => f x s) t) y
  let fxy := deriv (fun t => deriv (fun s => f s t) x) y
  let w := Real.sqrt (1 + fx ^ 2 + fy ^ 2)
  ((1 + fy ^ 2) * fxx - 2 * fx * fy * fxy + (1 + fx ^ 2) * fyy) / (2 * w ^ 3)

/-- A surface has constant mean curvature when each point lies on a `C²` graph of constant mean
curvature that agrees with the surface in a neighbourhood. -/
def HasConstantMeanCurvature (S : Set R3) : Prop :=
  ∀ x ∈ S, ∃ f : ℝ → ℝ → ℝ, ∃ H : ℝ, ∃ ε > 0,
    ContDiff ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2) ∧
      (∀ y z, graphMeanCurvature f y z = H) ∧
        ∃ e : R3 ≃ₗᵢ[ℝ] R3, ∀ y ∈ ball x ε ∩ S,
          ∃ u v : ℝ, e (y - x) = ![u, v, f u v]

/-- Three tangent planes meet at 120 degrees when the angle between their normals is 120 degrees. -/
def MeetsAtPlateauAngle (n₁ n₂ : R3) : Prop :=
  (∑ i, n₁ i * n₂ i) / (Real.sqrt (∑ i, n₁ i ^ 2) * Real.sqrt (∑ i, n₂ i ^ 2)) = -1 / 2

/-- A partition is a Plateau foam when each interface has constant mean curvature and interfaces
meet in threes at 120 degrees. -/
def IsPlateauFoam (cells : Set (Set R3)) : Prop :=
  HasConstantMeanCurvature (interfaces cells) ∧
    ∀ x ∈ interfaces cells,
      (∃ C D E, C ∈ cells ∧ D ∈ cells ∧ E ∈ cells ∧ C ≠ D ∧ D ≠ E ∧ C ≠ E ∧
        x ∈ frontier C ∩ frontier D ∩ frontier E) →
        ∃ n₁ n₂ n₃ : R3,
          n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₃ ≠ 0 ∧
            MeetsAtPlateauAngle n₁ n₂ ∧ MeetsAtPlateauAngle n₂ n₃ ∧ MeetsAtPlateauAngle n₃ n₁

/-- The Weaire–Phelan structure is an equal-volume Plateau foam whose cells correspond to the A15
Voronoi cells, with curved interfaces. -/
def IsWeairePhelanStructure (cells : Set (Set R3)) : Prop :=
  IsEqualVolumePartition cells ∧ IsPlateauFoam cells ∧
    ∃ cellOf : R3 → Set R3,
      (∀ p ∈ a15Lattice, cellOf p ∈ cells) ∧
        cells = cellOf '' a15Lattice ∧
          ∀ p ∈ a15Lattice, p ∈ cellOf p ∧
            volume (symmDiff (cellOf p) (voronoiCell p)) < ∞

/--
**The Weaire–Phelan conjecture.**

The Weaire–Phelan structure partitions Euclidean 3-space into equal-volume cells of least average
surface area.
-/
@[category research open, AMS 49 52]
theorem weaire_phelan_conjecture :
    ∃ wp : Set (Set R3), IsWeairePhelanStructure wp ∧
      ∀ cells : Set (Set R3), IsEqualVolumePartition cells →
        averageSurfaceArea wp ≤ averageSurfaceArea cells := by
  sorry

/-- The origin is an A15 site. -/
@[category test, AMS 49 52]
theorem origin_mem_a15 : (![0, 0, 0] : R3) ∈ a15Lattice := by
  refine ⟨![0, 0, 0], by simp [a15CellSites], 0, ?_⟩
  intro i
  simp

/-- A site lies in its own Voronoi cell. -/
@[category test, AMS 49 52]
theorem mem_voronoiCell (p : R3) : p ∈ voronoiCell p := by
  intro q hq
  simp [dist_self]

/-- The empty set has volume zero. -/
@[category test, AMS 49 52]
theorem volume_empty_r3 : volume (∅ : Set R3) = 0 :=
  measure_empty

/-- The empty set has two-dimensional Hausdorff measure zero. -/
@[category test, AMS 49 52]
theorem hausdorff_empty_r3 : Measure.hausdorffMeasure 2 (∅ : Set R3) = 0 :=
  measure_empty

/-- Every cell of an equal-volume partition has the same volume. -/
@[category test, AMS 49 52]
theorem equalVolume_same {cells : Set (Set R3)} (h : IsEqualVolumePartition cells)
    {C D : Set R3} (hC : C ∈ cells) (hD : D ∈ cells) :
    volume C = volume D := by
  rcases h.2.1 with ⟨v, _, hv⟩
  rw [hv C hC, hv D hD]

end WeairePhelanConjecture
