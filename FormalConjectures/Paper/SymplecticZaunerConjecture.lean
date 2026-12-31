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
# Symplectic Zauner's Conjecture

*References:*
- Kean Fallon, *Equiangular tight frames in real symplectic space: Zauner's conjecture and the
  skew Hadamard conjecture*, arXiv:2509.14463 (2025), Conjecture 2.
-/

@[expose] public section

namespace SymplecticZaunerConjecture

open Matrix

/-- The standard symplectic form matrix $\Omega = \begin{pmatrix} 0 & I_m \\ -I_m & 0 \end{pmatrix}$
on $\mathbb{R}^{2m}$, indexed by `Fin m ⊕ Fin m`. -/
def stdSymplecticMatrix (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- The symplectic adjoint (analysis operator) $\Phi^{\dagger} = \Phi^{\top} \Omega$ of a
$(2m) \times n$ real matrix $\Phi$ representing $n$ vectors in the real symplectic space
$\mathbb{R}_{\mathcal{S}}^{2m}$. -/
def symplecticAdjoint {m n : ℕ} (Φ : Matrix (Fin m ⊕ Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin m ⊕ Fin m) ℝ :=
  Φᵀ * stdSymplecticMatrix m

/-- A sequence of $n$ vectors in the real symplectic space $\mathbb{R}_{\mathcal{S}}^{2m}$
(represented as the columns of a $(2m) \times n$ real matrix $\Phi$) is a **$c$-tight frame**
(for $c > 0$) if its symplectic frame operator $\Phi \Phi^{\dagger}$ satisfies
$(\Phi \Phi^{\dagger})^2 = -c^2 I_{2m}$ (Proposition 16(iii) of Fallon 2025). -/
def IsSymplecticTightFrame {m n : ℕ} (Φ : Matrix (Fin m ⊕ Fin m) (Fin n) ℝ) (c : ℝ) : Prop :=
  0 < c ∧ (Φ * symplecticAdjoint Φ) ^ 2 = -(c ^ 2) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)

/-- A sequence of $n$ vectors in $\mathbb{R}_{\mathcal{S}}^{2m}$ is **equiangular** if there
exists $\mu > 0$ such that every off-diagonal entry of its symplectic Gram matrix
$\Phi^{\dagger} \Phi$ has absolute value $\mu$ (Definition 18 of Fallon 2025). -/
def IsSymplecticEquiangular {m n : ℕ} (Φ : Matrix (Fin m ⊕ Fin m) (Fin n) ℝ) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ ∀ i j : Fin n, i ≠ j → |(symplecticAdjoint Φ * Φ) i j| = μ

/-- A $(2m) \times n$ **equiangular tight frame (ETF) in real symplectic space**
$\mathbb{R}_{\mathcal{S}}^{2m}$ is a sequence of $n$ vectors that is both tight (for some
frame bound $c > 0$) and equiangular. -/
def IsSymplecticETF {m n : ℕ} (Φ : Matrix (Fin m ⊕ Fin m) (Fin n) ℝ) : Prop :=
  (∃ c : ℝ, IsSymplecticTightFrame Φ c) ∧ IsSymplecticEquiangular Φ

/--
**Symplectic Zauner's Conjecture** (Fallon 2025, Conjecture 2):
For every positive even dimension $d = 2m$ ($m \ge 1$) and every $n \in \mathbb{N}$, there exists
a $d \times n$ equiangular tight frame in the real symplectic space $\mathbb{R}_{\mathcal{S}}^{d}$
if and only if
- $n = d$ with $d \equiv 0 \pmod 4$ or $d = 2$, or
- $n = d + 1$ with $d \equiv 2 \pmod 4$.

(Note that for $d = 2$, both $n = 2$ and $n = 3$ satisfy the condition, corresponding via
Fallon's Theorem 3 to skew Hadamard matrices of orders $2$ and $4$.)
-/
@[category research open, AMS 15 42]
theorem symplectic_zauner_conjecture (m n : ℕ) (hm : 0 < m) :
    (∃ Φ : Matrix (Fin m ⊕ Fin m) (Fin n) ℝ, IsSymplecticETF Φ) ↔
      (n = 2 * m ∧ (4 ∣ 2 * m ∨ 2 * m = 2)) ∨ (n = 2 * m + 1 ∧ (2 * m) % 4 = 2) := by
  sorry

end SymplecticZaunerConjecture
