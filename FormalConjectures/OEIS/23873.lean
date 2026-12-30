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
# OEIS A023873

OEIS A023873 is the expansion of $\prod_{k \ge 1} (1 - x^k)^{-k^4}$, whose generating
function is $A(x) = \exp\bigl(\sum_{n \ge 1} \sigma_5(n) x^n / n\bigr)$.

Peter Bala defined, for an integer $m$, the sequence $u(n) = [x^n] A(x)^{m n}$, and
conjectured the supercongruence
$$u(n p^r) \equiv u(n p^{r-1}) \pmod{p^{3r}}$$
for all positive integers $n$ and $r$ and all primes $p \ge 7$.

*References:*
- [OEIS A023873](https://oeis.org/A023873)
-/

@[expose] public section

namespace OeisA023873

open PowerSeries

/-- The series $\sum_{n \ge 1} \sigma_5(n) x^n / n$ over $\mathbb{Q}$. -/
def logSeries : ℚ⟦X⟧ :=
  mk fun n => if n = 0 then 0 else (ArithmeticFunction.sigma 5 n : ℚ) / n

/-- The generating function $A(x) = \exp\bigl(\sum_{n \ge 1} \sigma_5(n) x^n / n\bigr)$
of OEIS A023873. -/
noncomputable def gen : ℚ⟦X⟧ := subst logSeries (exp ℚ)

/-- The series $A(x)^e$ for an integer exponent $e$, using the inverse series when $e$ is
negative. The constant term of $A(x)$ is $1$. -/
noncomputable def power (e : ℤ) : ℚ⟦X⟧ :=
  if 0 ≤ e then gen ^ e.toNat else (invOfUnit gen 1) ^ (-e).toNat

/-- The coefficient $u(m, n) = [x^n] A(x)^{m n}$, for an integer $m$. -/
noncomputable def u (m : ℤ) (n : ℕ) : ℚ :=
  coeff n (power (m * n))

/-- Bala's supercongruence conjecture: for every integer $m$, all $n, r \ge 1$ and every
prime $p \ge 7$, the difference $u(m, n p^r) - u(m, n p^{r-1})$ is an integer divisible by
$p^{3r}$. -/
@[category research open, AMS 11]
theorem bala_supercongruence (m : ℤ) (n r p : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hp : Nat.Prime p) (hp7 : 7 ≤ p) :
    ∃ z : ℤ, (z : ℚ) = u m (n * p ^ r) - u m (n * p ^ (r - 1)) ∧
      (p : ℤ) ^ (3 * r) ∣ z := by
  sorry

end OeisA023873
