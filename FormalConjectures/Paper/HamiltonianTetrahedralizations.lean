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
# Hamiltonian tetrahedralizations

A tetrahedralization of a convex polytope in $\\mathbb{R}^3$ partitions the polytope into
tetrahedra whose vertices are vertices of the polytope. Its dual graph has a vertex for each
tetrahedron and an edge when two tetrahedra share a triangular face.

Arkin, Held, Mitchell and Skiena asked whether every convex polytope in $\\mathbb{R}^3$ has a
tetrahedralization, using only the vertices of the polytope, whose dual graph has a Hamiltonian
path. The question is open. It is known when every vertex has degree at most $4$.

*References:*
* [AHMS96] E. M. Arkin, M. Held, J. S. B. Mitchell and S. S. Skiena (1996). Hamiltonian
  triangulations for fast rendering. *The Visual Computer* 12, pp. 429--444.
* [TOPP 29](https://topp.openproblem.net/p29), Hamiltonian tetrahedralizations.
*-/

@[expose] public section

namespace HamiltonianTetrahedralizations

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Every point of `P` is a vertex of the convex hull of `P`. -/
def InConvexPosition (P : Finset Point) : Prop :=
  ∀ p ∈ P, p ∉ convexHull ℝ ((P.erase p : Finset Point) : Set Point)

/-- A tetrahedralization of the convex hull of `P` that uses only points of `P` as vertices.
The tetrahedra are nondegenerate, cover the convex hull, use every point of `P`, and meet
face to face. -/
def IsTetrahedralization (P : Finset Point) (T : Finset (Finset Point)) : Prop :=
  (∀ S ∈ T, S ⊆ P ∧ S.card = 4 ∧ AffineIndependent ℝ ((↑) : S → Point)) ∧
    (∀ p ∈ P, ∃ S ∈ T, p ∈ S) ∧
    (∀ x ∈ convexHull ℝ (P : Set Point), ∃ S ∈ T, x ∈ convexHull ℝ (S : Set Point)) ∧
    ∀ S ∈ T, ∀ U ∈ T,
      convexHull ℝ (S : Set Point) ∩ convexHull ℝ (U : Set Point) =
        convexHull ℝ ((S ∩ U : Finset Point) : Set Point)

/-- Two tetrahedra are adjacent in the dual graph when they share a triangular face. -/
def DualAdjacent (S U : Finset Point) : Prop :=
  S ≠ U ∧ (S ∩ U).card = 3

/-- The dual graph of `T` has a Hamiltonian path: the tetrahedra can be listed so that
consecutive tetrahedra share a triangular face. -/
def DualHamiltonianPath (T : Finset (Finset Point)) : Prop :=
  ∃ l : List (Finset Point),
    l.Nodup ∧ l.toFinset = T ∧
      ∀ i, i + 1 < l.length → DualAdjacent l[i]! l[i + 1]!

/-- A single tetrahedron is a tetrahedralization of its four vertices. -/
@[category test, AMS 52]
theorem singleton_tetrahedralization {P : Finset Point} (hP : P.card = 4)
    (hind : AffineIndependent ℝ ((↑) : P → Point)) :
    IsTetrahedralization P {P} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    simp only [Finset.mem_singleton] at hS
    subst hS
    exact ⟨subset_rfl, hP, hind⟩
  · intro p hp
    exact ⟨P, Finset.mem_singleton_self P, hp⟩
  · intro x hx
    exact ⟨P, Finset.mem_singleton_self P, hx⟩
  · intro S hS U hU
    simp only [Finset.mem_singleton] at hS hU
    subst hS
    subst hU
    simp

/-- The dual graph of a single tetrahedron has a Hamiltonian path. -/
@[category test, AMS 52]
theorem dualHamiltonianPath_singleton (S : Finset Point) :
    DualHamiltonianPath {S} := by
  refine ⟨[S], by simp, by simp, ?_⟩
  intro i hi
  simp at hi

/-- Dual adjacency is symmetric. -/
@[category test, AMS 52]
theorem dualAdjacent_comm {S U : Finset Point} : DualAdjacent S U ↔ DualAdjacent U S := by
  constructor <;> intro h
  · exact ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩
  · exact ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩

/-- A tetrahedron is not adjacent to itself in the dual graph. -/
@[category test, AMS 52]
theorem not_dualAdjacent_self (S : Finset Point) : ¬ DualAdjacent S S := by
  intro h
  exact h.1 rfl

/--
**Hamiltonian tetrahedralizations.**

Does every convex polytope in $\\mathbb{R}^3$ with at least four vertices admit a
tetrahedralization, using only those vertices, whose dual graph has a Hamiltonian path?
-/
@[category research open, question, AMS 52]
theorem hamiltonian_tetrahedralizations :
    ∀ P : Finset Point, 4 ≤ P.card → InConvexPosition P →
      ∃ T : Finset (Finset Point), IsTetrahedralization P T ∧ DualHamiltonianPath T := by
  sorry

end HamiltonianTetrahedralizations
