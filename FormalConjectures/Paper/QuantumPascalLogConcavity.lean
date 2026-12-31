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
# Gutiérrez–Krattenthaler Conjecture on Strong Schur Log-Concavity of the Quantum Pascal Triangle

*References:*
- Álvaro Gutiérrez and Christian Krattenthaler, *Schur log-concavity and the quantum Pascal
  triangle*, arXiv:2509.22648 (2025/2026), Conjecture 2.
-/

@[expose] public section

namespace QuantumPascalLogConcavity

open LaurentPolynomial

/-- The centred quantum binomial coefficient
$\begin{bmatrix} n \\ k \end{bmatrix} \in \mathbb{Z}[q, q^{-1}]$ for $n, k \in \mathbb{N}$,
defined by the quantum Pascal recurrence
$\begin{bmatrix} n + 1 \\ k + 1 \end{bmatrix} = q^{-(k+1)} \begin{bmatrix} n \\ k + 1 \end{bmatrix} + q^{n - k} \begin{bmatrix} n \\ k \end{bmatrix}$. -/
noncomputable def qBinom : ℕ → ℕ → LaurentPolynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    T (-(k + 1 : ℤ)) * qBinom n (k + 1) + T ((n : ℤ) - (k : ℤ)) * qBinom n k

/-- The centred quantum binomial coefficient $\begin{bmatrix} n \\ k \end{bmatrix}$ extended to
integer arguments $n, k \in \mathbb{Z}$, vanishing whenever $k < 0$ or $k > n$. -/
noncomputable def qBinomInt (n k : ℤ) : LaurentPolynomial ℤ :=
  if 0 ≤ k ∧ k ≤ n then qBinom n.toNat k.toNat else 0

/-- A Laurent polynomial $f \in \mathbb{Z}[q, q^{-1}]$ is **Schur positive** (in two variables
with $x_1 x_2 = 1$, i.e., a non-negative integer combination of quantum integers $[m]$,
equivalently a centred unimodal Laurent polynomial with non-negative coefficients in step $2$)
if $f(q^{-1}) = f(q)$, every coefficient is non-negative, and the coefficients are weakly
decreasing in steps of $2$ for non-negative exponents: $[q^{d+2}] f \le [q^d] f$ for all
$d \ge 0$. -/
def IsUnimodalCentredNonneg (f : LaurentPolynomial ℤ) : Prop :=
  (∀ d : ℤ, f.coeff (-d) = f.coeff d) ∧
  (∀ d : ℤ, 0 ≤ f.coeff d) ∧
  (∀ d : ℤ, 0 ≤ d → f.coeff (d + 2) ≤ f.coeff d)

/-- A sequence $a : \mathbb{N} \to \mathbb{Z}[q, q^{-1}]$ of Laurent polynomials is **strongly
Schur log-concave** if for all $m \ge 1$ and $i \ge 0$, the difference
$a_{m+i}(q) a_m(q) - a_{m+i+1}(q) a_{m-1}(q)$ is a centred unimodal Laurent polynomial with
non-negative coefficients. -/
def IsStronglySchurLogConcave (a : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∀ (m i : ℕ), 1 ≤ m →
    IsUnimodalCentredNonneg (a (m + i) * a m - a (m + i + 1) * a (m - 1))

/--
**Gutiérrez–Krattenthaler Conjecture 2** (arXiv:2509.22648):
For all integers $n \ge k \ge 0$, $\alpha \ge -1$, and $\beta \ge 0$, the diagonal of the
quantum Pascal triangle
$$\begin{bmatrix} n \\ k \end{bmatrix},\;
  \begin{bmatrix} n - \alpha \\ k + \beta \end{bmatrix},\;
  \begin{bmatrix} n - 2\alpha \\ k + 2\beta \end{bmatrix},\; \dots$$
is strongly Schur log-concave.
-/
@[category research open, AMS 5]
theorem quantum_pascal_diagonal_strongly_schur_log_concave
    (n k : ℕ) (hkn : k ≤ n) (α : ℤ) (hα : -1 ≤ α) (β : ℕ) :
    IsStronglySchurLogConcave
      (fun j : ℕ => qBinomInt ((n : ℤ) - (j : ℤ) * α) ((k : ℤ) + (j : ℤ) * (β : ℤ))) := by
  sorry

end QuantumPascalLogConcavity
