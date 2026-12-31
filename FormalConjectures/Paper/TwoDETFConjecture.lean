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
# The $d \times 2d$ Complex Equiangular Tight Frame Conjectures

*Reference:*
- Joseph W. Iverson, John Jasper, and Dustin G. Mixon,
  *More on the optimal arrangement of $2d$ lines in $\mathbb{C}^d$*,
  arXiv:2410.17379 (2024).
- Cole Fallon and Joseph W. Iverson,
  *Doubling equiangular tight frames* (2023).

An $n$-point complex *equiangular tight frame* (ETF) in $\mathbb{C}^d$ is a matrix
$\Phi \in \mathbb{C}^{d \times n}$ with unit-norm columns whose Gram matrix $\Phi^* \Phi$
has off-diagonal entries of constant modulus and whose frame operator $\Phi \Phi^*$ is a
scalar multiple of the identity matrix.

Fallon and Iverson conjectured that a $d \times 2d$ complex ETF exists for every $d \ge 1$
(the *weak $d \times 2d$ conjecture*). Iverson, Jasper, and Mixon (arXiv:2410.17379) further
conjectured that for every $d \ge 1$, there exists a *2-circulant* $d \times 2d$ complex ETF,
meaning one composed of two $d \times d$ circulant blocks placed side by side. They verified
this strengthening rigorously for all $d \le 165$ and numerically for $d \le 1500$.
-/

@[expose] public section

namespace TwoDETFConjecture

/-- A matrix $\Phi \in \mathbb{C}^{m \times n}$ is a complex *equiangular tight frame* (ETF) if:
1. every column has unit Euclidean norm, i.e. $(\Phi^* \Phi)_{jj} = 1$ for all $j$;
2. the off-diagonal entries of the Gram matrix $\Phi^* \Phi$ have constant modulus;
3. the frame operator $\Phi \Phi^*$ is a scalar multiple of the identity matrix. -/
def IsEquiangularTightFrame {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m n ℂ) : Prop :=
  (∀ j : n, (Φ.conjTranspose * Φ) j j = 1) ∧
  (∃ c : ℝ, ∀ j k : n, j ≠ k → ‖(Φ.conjTranspose * Φ) j k‖ = c) ∧
  (∃ a : ℂ, Φ * Φ.conjTranspose = a • (1 : Matrix m m ℂ))

/--
**Weak $d \times 2d$ ETF Conjecture** (Fallon–Iverson; Conjecture 1 in Iverson–Jasper–Mixon,
arXiv:2410.17379).
For every positive integer $d \ge 1$, there exists a $d \times 2d$ complex equiangular tight frame.
-/
@[category research open, AMS 15 52]
theorem weak_two_d_etf_conjecture (d : ℕ) (hd : 1 ≤ d) :
    ∃ Φ : Matrix (Fin d) (Fin (2 * d)) ℂ, IsEquiangularTightFrame Φ := by
  sorry

/--
**2-Circulant $d \times 2d$ ETF Conjecture** (Iverson–Jasper–Mixon, arXiv:2410.17379).
For every positive integer $d \ge 1$, there exists a $d \times 2d$ complex equiangular tight frame
consisting of two $d \times d$ circulant blocks placed side by side.
-/
@[category research open, AMS 15 52]
theorem two_circulant_etf_conjecture (d : ℕ) (hd : 1 ≤ d) :
    ∃ u v : Fin d → ℂ,
      IsEquiangularTightFrame
        (Matrix.of fun (i : Fin d) (j : Fin d ⊕ Fin d) =>
          Sum.elim (fun k => Matrix.circulant u i k) (fun k => Matrix.circulant v i k) j) := by
  sorry

end TwoDETFConjecture
