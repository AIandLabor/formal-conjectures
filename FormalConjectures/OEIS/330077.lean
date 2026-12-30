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
# OEIS A330077

Let $d(n)$ denote the number of divisors of $n$, and let $d_1 < d_2 < \dots < d_{d(n)}$ be the
divisors of $n$ in increasing order. The sequence A330077 is defined by the numerator of the
sum $H(n) = \sum_{1 \le i < j \le d(n)} \frac{1}{d_j - d_i}$. Erdős and Nicolas conjectured that
$H(n) < d(n)$ for all $n > 5040$.

*References:*
- [OEIS A330077](https://oeis.org/A330077)
-/

@[expose] public section

namespace OeisA330077

/-- The sum $H(n) = \sum_{i < j} 1/(d_j - d_i)$ over pairs of divisors of $n$,
with the divisors listed in increasing order. -/
def H (n : ℕ) : ℚ :=
  let divs := n.divisors.sort (· ≤ ·)
  (((List.range divs.length).map fun i =>
    ((List.range divs.length).map fun j =>
      if i < j then 1 / ((divs.getD j 0 : ℚ) - (divs.getD i 0 : ℚ)) else 0).sum).sum)

/-- Erdős and Nicolas conjecture: $H(n) < d(n)$ for all $n > 5040$. -/
@[category research open, AMS 11]
theorem erdos_nicolas : ∀ n : ℕ, 5040 < n → H n < (n.divisors.card : ℚ) := by
  sorry

end OeisA330077
