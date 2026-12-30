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
# OEIS A380290

The sequence A380290 is given by $a(n) = [x^n] \exp\bigl(n \sum_{k \ge 1} \sigma_3(k) x^k / k\bigr)$.
It is conjectured that $a(n p^r) \equiv a(n p^{r-1}) \pmod{p^{3r}}$ for every prime $p \ge 7$ and
all positive integers $n$ and $r$.

*References:*
- [OEIS A380290](https://oeis.org/A380290)
-/

@[expose] public section

namespace OeisA380290

open PowerSeries

/-- The series $n \sum_{k \ge 1} \sigma_3(k) x^k / k$. -/
noncomputable def logSeries (n : ℕ) : ℚ⟦X⟧ :=
  mk fun k => if k = 0 then 0 else (n : ℚ) * (ArithmeticFunction.sigma 3 k : ℚ) / k

/-- The term $a(n) = [x^n] \exp(n \sum_{k \ge 1} \sigma_3(k) x^k / k)$. -/
noncomputable def a (n : ℕ) : ℚ := coeff n (subst (logSeries n) (exp ℚ))

/-- Supercongruence conjecture: for primes $p \ge 7$ and $n, r \ge 1$,
$a(n p^r) - a(n p^{r-1})$ is an integer multiple of $p^{3r}$. -/
@[category research open, AMS 11]
theorem supercongruence :
    ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      ∃ z : ℤ, a (n * p ^ r) - a (n * p ^ (r - 1)) = (z : ℚ) * (p : ℚ) ^ (3 * r) := by
  sorry

end OeisA380290
