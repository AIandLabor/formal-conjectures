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
# Waring rank of the determinant

What is the Waring rank of the determinant of a generic $d \times d$ matrix over $\mathbb{C}$?

The Waring rank of a homogeneous form $F$ of degree $d$ is the least $r$ such that
$F = \ell_1^d + \cdots + \ell_r^d$ for linear forms $\ell_i$.

The $2 \times 2$ determinant has Waring rank $4$. For $d = 3$, the rank is at least
$14$ and at most $20$.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/waring_rank_of_determinant), Waring rank of determinant.
-/

@[expose] public section

namespace WaringRankOfDeterminant

abbrev Poly (d : ℕ) := MvPolynomial (Fin d × Fin d) ℂ

/-- The generic determinant, as a polynomial in the matrix entries. -/
noncomputable def genericDet (d : ℕ) : Poly d :=
  Matrix.det (fun i j => (MvPolynomial.X (i, j) : Poly d))

/-- A linear form is a homogeneous polynomial of degree 1, or zero. -/
def IsLinearForm {d : ℕ} (ℓ : Poly d) : Prop :=
  ℓ = 0 ∨ ℓ.IsHomogeneous 1

/-- $r$ is a Waring length of $F$ if $F$ is a sum of $r$ $d$-th powers of linear forms. -/
def HasWaringLength (d r : ℕ) (F : Poly d) : Prop :=
  ∃ ℓ : Fin r → Poly d, (∀ i, IsLinearForm (ℓ i)) ∧ F = ∑ i, (ℓ i) ^ d

/-- The Waring rank of the generic $d \times d$ determinant. -/
noncomputable def waringRankDet (d : ℕ) : ℕ :=
  sInf {r : ℕ | HasWaringLength d r (genericDet d)}

/--
The unknown value of the Waring rank of the generic determinant.
Known values and bounds: rank $4$ for $d = 2$; for $d = 3$, at least $14$ and at most $20$.
-/
noncomputable def waring_rank_of_determinant.answer (d : ℕ) : ℕ := sorry

/--
**Waring rank of the determinant.**

Determine the Waring rank of the determinant of a generic $d \times d$ matrix.
-/
@[category research open, question value, AMS 13]
theorem waring_rank_of_determinant (d : ℕ) (hd : 2 ≤ d) :
    waringRankDet d = waring_rank_of_determinant.answer d := by
  sorry

@[category test, AMS 13]
theorem two_le_three : 2 ≤ 3 := by decide

@[category test, AMS 13]
theorem zero_linear (d : ℕ) : IsLinearForm (0 : Poly d) :=
  Or.inl rfl

@[category test, AMS 13]
theorem variable_linear (d : ℕ) (ij : Fin d × Fin d) :
    IsLinearForm (MvPolynomial.X ij : Poly d) :=
  Or.inr (MvPolynomial.isHomogeneous_X ℂ ij)

end WaringRankOfDeterminant
