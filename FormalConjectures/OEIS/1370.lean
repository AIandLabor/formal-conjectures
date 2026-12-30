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
# OEIS A001370

The sequence $a(n)$ is defined as the sum of decimal digits of $2^n$.
It is conjectured that $a(n) \sim \frac{9}{2} n \log_{10} 2$, or equivalently,
$\lim_{n \to \infty} \frac{a(n)}{n} = \frac{9}{2} \log_{10} 2$.

*References:*
- [OEIS A001370](https://oeis.org/A001370).
-/

@[expose] public section

namespace OeisA001370

open Filter

/-- The sum of the decimal digits of $2^n$. -/
def a (n : ℕ) : ℕ :=
  (Nat.digits 10 (2 ^ n)).sum

/-- It is conjectured that the sum of the decimal digits of $2^n$, divided by $n$,
tends to $\frac{9}{2} \log_{10} 2$ as $n \to \infty$. -/
@[category research open, AMS 11]
theorem oeis_A001370 :
    Tendsto (fun n => (a n : Real) / n) atTop (nhds (9 * Real.logb 10 2 / 2)) := by
  sorry

end OeisA001370
