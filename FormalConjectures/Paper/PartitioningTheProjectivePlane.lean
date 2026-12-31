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
# Partitioning the projective plane

The projective plane here is the set of lines through the origin in $\mathbb{R}^3$.
A subset is octahedral if all of its lines pass through the closure of two opposite
faces of a regular octahedron centered at the origin. It is weakly octahedral if
every three of its lines form an octahedral set.

If the projective plane is partitioned into four weakly octahedral sets, must each
of them be octahedral?

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/partitioning_the_projective_plane), Partitioning the Projective Plane.
-/

@[expose] public section

namespace PartitioningTheProjectivePlane

abbrev Vec := Fin 3 → ℝ

/-- A line through the origin, represented by a one-dimensional subspace. -/
abbrev Line := {L : Submodule ℝ Vec // Module.finrank ℝ L = 1}

/-- A nonzero vector spanning the line. -/
def Spans (v : Vec) (L : Line) : Prop :=
  v ≠ 0 ∧ v ∈ L.1

/-- All coordinates are nonnegative, or all are nonpositive. -/
def SameClosedOrthant (v : Vec) : Prop :=
  (∀ i, 0 ≤ v i) ∨ (∀ i, v i ≤ 0)

/-- The set of lines is octahedral when, after an orthogonal change of coordinates,
every line meets the closure of one of two opposite faces of the standard octahedron. -/
def Octahedral (S : Set Line) : Prop :=
  ∃ U : Matrix (Fin 3) (Fin 3) ℝ, U.transpose * U = 1 ∧
    ∀ L ∈ S, ∃ v : Vec, Spans v L ∧ SameClosedOrthant (U.mulVec v)

/-- Weakly octahedral: every set of three lines contained in $S$ is octahedral. -/
def WeaklyOctahedral (S : Set Line) : Prop :=
  ∀ T : Set Line, T ⊆ S → T.ncard = 3 → Octahedral T

/--
**Partitioning the projective plane.**

If the projective plane is partitioned into four weakly octahedral sets,
must each of those sets be octahedral?
-/
@[category research open, question, AMS 52]
theorem partitioning_the_projective_plane :
    ∀ S : Fin 4 → Set Line,
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
      (⋃ i, S i) = Set.univ →
      (∀ i, WeaklyOctahedral (S i)) →
      ∀ i, Octahedral (S i) := by
  sorry

@[category test, AMS 52]
theorem zero_not_span (L : Line) : ¬ Spans (0 : Vec) L := by
  intro h
  exact h.1 rfl

@[category test, AMS 52]
theorem positive_orthant : SameClosedOrthant (fun _ => (1 : ℝ)) :=
  Or.inl (by intro i; norm_num)

@[category test, AMS 52]
theorem negative_orthant : SameClosedOrthant (fun _ => (-1 : ℝ)) :=
  Or.inr (by intro i; norm_num)

end PartitioningTheProjectivePlane
