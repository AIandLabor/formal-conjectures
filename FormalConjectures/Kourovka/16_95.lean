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
# Kourovka Problem 16.95

J. G. Thompson conjectured that for every field `F` and every invertible matrix `A`,
there is a permutation matrix `P` such that `A * P` is cyclic: its minimal polynomial
equals its characteristic polynomial.

*References:*
* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 16.95.
-/

@[expose] public section

namespace Kourovka.«16.95»

/-- The permutation matrix of `σ`. -/
def permMatrix {n : ℕ} (F : Type*) [Field F] (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) F :=
  fun i j => if i = σ j then 1 else 0

/-- A matrix is cyclic when its minimal polynomial equals its characteristic polynomial. -/
def IsCyclicMatrix {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) : Prop :=
  minpoly F A = A.charpoly

/--
**Kourovka 16.95.**

For every field `F` and every invertible `n × n` matrix `A`, is there a permutation matrix `P`
such that `A * P` is cyclic?
-/
@[category research open, question, AMS 15 20]
theorem kourovka_16_95 :
    ∀ (F : Type) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
      IsUnit A → ∃ σ : Equiv.Perm (Fin n), IsCyclicMatrix (A * permMatrix F σ) := by
  sorry

/-- The identity permutation gives the identity matrix. -/
@[category test, AMS 15 20]
theorem permMatrix_one {n : ℕ} (F : Type*) [Field F] :
    permMatrix F (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [permMatrix, Matrix.one_apply, h]

/-- A permutation matrix has a one in each column at the image row. -/
@[category test, AMS 15 20]
theorem permMatrix_apply_self {n : ℕ} (F : Type*) [Field F] (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    permMatrix F σ (σ j) j = 1 := by
  simp [permMatrix]

/-- The characteristic polynomial of the zero matrix of size zero is one? The 1 by 1 identity is cyclic? -/
@[category test, AMS 15]
theorem permMatrix_one_apply {n : ℕ} (F : Type*) [Field F] (i : Fin n) :
    permMatrix F (1 : Equiv.Perm (Fin n)) i i = 1 := by
  simp [permMatrix]

/-- Multiplying by the identity permutation matrix does not change a matrix. -/
@[category test, AMS 15 20]
theorem mul_permMatrix_one {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) :
    A * permMatrix F (1 : Equiv.Perm (Fin n)) = A := by
  rw [permMatrix_one, mul_one]

end Kourovka.«16.95»
