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
# Galois groups of random integer matrices

*Reference:* Theresa C. Anderson and Evan M. O'Dorney, *Galois groups of random integer
matrices*, [arXiv:2506.06463](https://arxiv.org/abs/2506.06463) (2025/2026), Conjecture 1.2.

For an integer $n \ge 2$ and a bound $T \in \mathbb{N}$, let $M_n(T)$ denote the number of
$n \times n$ integer matrices $A = [a_{ij}]$ with $\|A\|_\infty = \max_{i,j} |a_{ij}| \le T$
whose characteristic polynomial $\chi_A \in \mathbb{Q}[X]$ does not have Galois group isomorphic
to the full symmetric group $S_n$.

Strengthening an earlier speculation of Rivin for reducible characteristic polynomials, Anderson
and O'Dorney conjecture that as $T \to \infty$,
$$M_n(T) \asymp T^{n^2 - n + 1} \log T.$$
-/

@[expose] public section

namespace GaloisRandomIntegerMatrices

/-- The finite set of $n \times n$ integer matrices with $\ell_\infty$-norm at most $T$, i.e.
entries in $\{-T, \dots, T\}$. -/
def boundedIntMatrices (n T : ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) :=
  Fintype.piFinset fun _ : Fin n =>
    Fintype.piFinset fun _ : Fin n => Finset.Icc (-(T : ℤ)) (T : ℤ)

/-- The count $M_n(T)$ of $n \times n$ integer matrices $A$ with $\max_{i,j} |a_{ij}| \le T$
whose characteristic polynomial $\chi_A \in \mathbb{Q}[X]$ does not have Galois group
isomorphic to the symmetric group $S_n$. -/
noncomputable def nonGenericGaloisCount (n T : ℕ) : ℕ :=
  letI := Classical.decPred (fun A : Matrix (Fin n) (Fin n) ℤ =>
    ¬ Nonempty ((A.map (Int.cast : ℤ → ℚ)).charpoly.Gal ≃* Equiv.Perm (Fin n)))
  ((boundedIntMatrices n T).filter fun A =>
    ¬ Nonempty ((A.map (Int.cast : ℤ → ℚ)).charpoly.Gal ≃* Equiv.Perm (Fin n))).card

/--
**Anderson–O'Dorney Conjecture (2025), Conjecture 1.2:**
For every integer $n \ge 2$, as $T \to \infty$, the number $M_n(T)$ of $n \times n$ integer
matrices with entries in $[-T, T]$ whose characteristic polynomial over $\mathbb{Q}$ does not
have full symmetric Galois group $S_n$ satisfies
$$M_n(T) \asymp T^{n^2 - n + 1} \log T.$$
-/
@[category research open, AMS 11 12]
theorem galois_random_integer_matrices (n : ℕ) (hn : 2 ≤ n) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      c₁ * (T : ℝ) ^ (n ^ 2 - n + 1) * Real.log (T : ℝ) ≤ (nonGenericGaloisCount n T : ℝ) ∧
      (nonGenericGaloisCount n T : ℝ) ≤ c₂ * (T : ℝ) ^ (n ^ 2 - n + 1) * Real.log (T : ℝ) := by
  sorry

end GaloisRandomIntegerMatrices
