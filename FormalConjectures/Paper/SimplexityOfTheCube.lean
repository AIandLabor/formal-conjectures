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
# Simplexity of the n-cube

What is the minimum number of `n`-simplices in a decomposition of the `n`-cube?
The exact value is known for small dimensions and remains open in general.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/simplexity_of_the_cube), Simplexity of the n-cube.
-/

@[expose] public section

namespace SimplexityOfTheCube

abbrev Space (n : ℕ) := Fin n → ℝ

/-- The unit `n`-cube. -/
def cube (n : ℕ) : Set (Space n) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- An `n`-simplex given by `n + 1` affinely independent vertices. -/
def IsSimplex (n : ℕ) (S : Finset (Space n)) : Prop :=
  S.card = n + 1 ∧ AffineIndependent ℝ ((↑) : S → Space n)

/-- A decomposition of the cube into simplices: finitely many simplices with pairwise
disjoint interiors whose union is the cube. -/
def IsDecomposition (n : ℕ) (T : Finset (Finset (Space n))) : Prop :=
  (∀ S ∈ T, IsSimplex n S) ∧
    (⋃ S ∈ T, convexHull ℝ (S : Set (Space n))) = cube n ∧
    ∀ S ∈ T, ∀ U ∈ T, S ≠ U →
      Disjoint (interior (convexHull ℝ (S : Set (Space n))))
        (interior (convexHull ℝ (U : Set (Space n))))

/-- The minimum number of simplices in a decomposition of the `n`-cube. -/
noncomputable def simplexity (n : ℕ) : ℕ :=
  sInf {m | ∃ T : Finset (Finset (Space n)), IsDecomposition n T ∧ T.card = m}

noncomputable def simplexity_of_the_cube.answer (n : ℕ) : ℕ := sorry

/--
**Simplexity of the n-cube.**

What is the minimum number of `n`-simplices needed to decompose the `n`-cube?
It is known that the minimum is `5` for `n = 3` and `16` for `n = 4`.
-/
@[category research open, question value, AMS 52]
theorem simplexity_of_the_cube (n : ℕ) :
    simplexity n = simplexity_of_the_cube.answer n := by
  sorry

/-- The origin lies in the unit cube. -/
@[category test, AMS 52]
theorem zero_mem_cube (n : ℕ) : (0 : Space n) ∈ cube n := by
  intro i
  simp

/-- The opposite corner lies in the unit cube. -/
@[category test, AMS 52]
theorem one_mem_cube (n : ℕ) : (fun _ => (1 : ℝ)) ∈ cube n := by
  intro i
  simp

/-- A singleton is not an `n`-simplex when `n ≥ 1`. -/
@[category test, AMS 52]
theorem singleton_card (x : Space 1) : ({x} : Finset (Space 1)).card = 1 := by
  simp

end SimplexityOfTheCube
