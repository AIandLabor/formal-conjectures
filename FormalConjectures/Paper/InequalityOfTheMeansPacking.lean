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
# Inequality of the means

Is it possible to pack $n^n$ rectangular $n$-dimensional boxes, each of which has
side lengths $a_1,\ldots,a_n$, inside an $n$-dimensional cube with side length
$a_1 + \cdots + a_n$?

A positive answer would strengthen the arithmetic-geometric mean inequality,
because the volume of the cube is at least the total volume of the boxes.
The cases $n = 1, 2, 3$ are known, as is every $n$ of the form $2^a 3^b$.

*Reference:* [Open Problem Garden, Inequality of the means](https://openproblemgarden.org/op/inequality_of_the_means)
-/

@[expose] public section

namespace InequalityOfTheMeansPacking

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/--
An axis-aligned box whose side lengths are a permutation of `a`, with lower corner `x`.
-/
def box {n : ℕ} (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (x : Point n) : Set (Point n) :=
  {y | ∀ i, x i ≤ y i ∧ y i ≤ x i + a (σ i)}

/-- The cube `[0, s]^n`. -/
def cube (n : ℕ) (s : ℝ) : Set (Point n) :=
  {y | ∀ i, 0 ≤ y i ∧ y i ≤ s}

/--
`n^n` axis-aligned copies of the box with side lengths `a` pack into the cube of side
`∑ a`, allowing each copy to permute the side lengths.
-/
def Packs (n : ℕ) (a : Fin n → ℝ) : Prop :=
  ∃ place : Fin (n ^ n) → Equiv.Perm (Fin n) × Point n,
    (∀ k, box a (place k).1 (place k).2 ⊆ cube n (∑ i, a i)) ∧
    ∀ k l, k ≠ l →
      Disjoint (interior (box a (place k).1 (place k).2))
        (interior (box a (place l).1 (place l).2))

/--
**Inequality of the means.**

For every `n ≥ 1` and every choice of positive side lengths, can `n^n` copies of the
rectangular box with those side lengths be packed into the cube whose side is their sum?
-/
@[category research open, question, AMS 52]
theorem inequality_of_the_means :
    ∀ n : ℕ, 1 ≤ n → ∀ a : Fin n → ℝ, (∀ i, 0 < a i) → Packs n a := by
  sorry

/-- A box with nonnegative side lengths contains its lower corner. -/
@[category test, AMS 52]
theorem lower_corner_mem_box {n : ℕ} (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (x : Point n) (ha : ∀ i, 0 ≤ a i) : x ∈ box a σ x := by
  intro i
  exact ⟨le_rfl, le_add_of_nonneg_right (ha (σ i))⟩

/-- The origin lies in the cube of side length zero. -/
@[category test, AMS 52]
theorem origin_mem_cube_zero (n : ℕ) : (0 : Point n) ∈ cube n 0 := by
  intro i
  simp

/-- There is one permutation of a one-element index type. -/
@[category test, AMS 52]
theorem perm_fin_one : Nonempty (Equiv.Perm (Fin 1)) :=
  ⟨Equiv.refl _⟩

end InequalityOfTheMeansPacking
