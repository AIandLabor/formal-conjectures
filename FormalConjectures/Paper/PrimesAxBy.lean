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
# Primes of the Form $ax + by$ Below the Frobenius Number

*References:*
- Yong-Gao Chen and Hui Zhu, *Primes of the form $ax + by$*, arXiv:2506.03620 (2025),
  Conjectures 1.4 and 1.5.
-/

@[expose] public section

namespace PrimesAxBy

/-- The Frobenius number $s(a, b) = ab - a - b$ of two coprime positive integers $a, b$. -/
def frobeniusNumber (a b : ℕ) : ℕ := a * b - a - b

/-- Membership in the numerical semigroup $T(a, b) = \{ ax + by : x, y \in \mathbb{Z}_{\ge 0} \}$. -/
def IsRepresentable (a b n : ℕ) : Prop :=
  ∃ x y : ℕ, a * x + b * y = n

/-- The number $\pi(a, b)$ of primes $p \le s(a, b)$ that belong to $T(a, b)$. -/
noncomputable def representablePrimeCount (a b : ℕ) : ℕ := by
  classical
  exact ((Finset.range (frobeniusNumber a b + 1)).filter
    (fun p => Nat.Prime p ∧ IsRepresentable a b p)).card

/--
**Chen–Zhu Conjecture 1.4** (arXiv:2506.03620):
For all coprime integers $3 \le a < b$,
$$\pi(a, b) \ge \frac{13}{66} \pi(s(a, b)),$$
and equality holds if and only if $a = 3$ and $b = 166$.
-/
@[category research open, AMS 11]
theorem chen_zhu_lower_bound (a b : ℕ) (ha : 3 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b) :
    (13 / 66 : ℚ) * (Nat.primeCounting (frobeniusNumber a b) : ℚ) ≤
      (representablePrimeCount a b : ℚ) ∧
    ((representablePrimeCount a b : ℚ) =
      (13 / 66 : ℚ) * (Nat.primeCounting (frobeniusNumber a b) : ℚ) ↔
        a = 3 ∧ b = 166) := by
  sorry

/--
**Chen–Zhu Conjecture 1.5** (arXiv:2506.03620):
For all coprime integers $3 \le a < b$,
$$\pi(a, b) \le \frac{1}{2} \pi(s(a, b)),$$
and equality holds if and only if $a = 3$ and $b = 5$.
-/
@[category research open, AMS 11]
theorem chen_zhu_upper_bound (a b : ℕ) (ha : 3 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b) :
    (representablePrimeCount a b : ℚ) ≤
      (1 / 2 : ℚ) * (Nat.primeCounting (frobeniusNumber a b) : ℚ) ∧
    ((representablePrimeCount a b : ℚ) =
      (1 / 2 : ℚ) * (Nat.primeCounting (frobeniusNumber a b) : ℚ) ↔
        a = 3 ∧ b = 5) := by
  sorry

end PrimesAxBy
