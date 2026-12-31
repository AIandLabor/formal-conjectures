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
# Alon–Tarsi basis conjecture

If $B_1,\ldots,B_p$ are invertible $n \times n$ matrices with entries in $\mathbb{Z}/p\mathbb{Z}$
for a prime $p$, then some $n \times (p-1)n$ submatrix of $[B_1 \cdots B_p]$ is an
Alon–Tarsi basis: the permanent of the matrix obtained by stacking $p-1$ copies of it
is nonzero.

This implies the additive basis conjecture, which was proved in December 2026 in the
form that $2(p-1)$ bases suffice. The permanent statement for $p$ invertible matrices
is the stronger Alon–Tarsi form.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/the_alon_tarsi_basis_conjecture), The Alon–Tarsi basis conjecture.
* N. Alon, N. Linial, R. Meshulam, Additive bases of vector spaces over prime fields, J. Combin. Theory Ser. A 57 (1991), 203–210.
-/

@[expose] public section

namespace AlonTarsiBasis

/-- The permanent of a square matrix. -/
noncomputable def permanent {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, M i (σ i)

/-- Stack $p-1$ copies of an $n \times m$ matrix, producing a matrix with $(p-1)n$ rows. -/
def stackCopies {n m p : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin m) R) : Matrix (Fin (p - 1) × Fin n) (Fin m) R :=
  fun ij j => A ij.2 j

/-- Permanent of a square matrix indexed by an arbitrary finite type. -/
noncomputable def permanentOn {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]
    (M : Matrix ι ι R) : R :=
  ∑ σ : Equiv.Perm ι, ∏ i, M i (σ i)

/-- An $n \times (p-1)n$ matrix is an Alon–Tarsi basis when the permanent of its
$(p-1)$-fold row stack is nonzero. The columns are reindexed by `finProdFinEquiv`. -/
def IsATBasis (p n : ℕ) (A : Matrix (Fin n) (Fin ((p - 1) * n)) (ZMod p)) : Prop :=
  permanentOn (fun (r c : Fin (p - 1) × Fin n) =>
    stackCopies (p := p) A r (finProdFinEquiv c)) ≠ 0

/-- Columns of the concatenation $[B_1 \cdots B_p]$. -/
def concatColumns {p n : ℕ}
    (B : Fin p → Matrix (Fin n) (Fin n) (ZMod p)) :
    Matrix (Fin n) (Fin p × Fin n) (ZMod p) :=
  fun i jk => B jk.1 i jk.2

/--
**Alon–Tarsi basis conjecture.**

For a prime $p$, any $p$ invertible $n \times n$ matrices over $\mathbb{Z}/p\mathbb{Z}$
contain, among their columns, an $n \times (p-1)n$ Alon–Tarsi basis.
-/
@[category research open, question, AMS 15]
theorem alon_tarsi_basis :
    ∀ (p n : ℕ) (_ : p.Prime) (_ : 0 < n)
      (B : Fin p → Matrix (Fin n) (Fin n) (ZMod p)),
      (∀ i, (B i).det ≠ 0) →
      ∃ cols : Fin ((p - 1) * n) → Fin p × Fin n,
        Function.Injective cols ∧
        IsATBasis p n (fun i j => concatColumns B i (cols j)) := by
  sorry

@[category test, AMS 15]
theorem permanent_const_one :
    permanent (fun _ _ : Fin 1 => (1 : ℚ)) = 1 := by
  simp [permanent]

@[category test, AMS 15]
theorem permanent_zero_matrix :
    permanent (0 : Matrix (Fin 2) (Fin 2) ℚ) = 0 := by
  simp [permanent]

@[category test, AMS 15]
theorem prime_three : Nat.Prime 3 := by decide

end AlonTarsiBasis
