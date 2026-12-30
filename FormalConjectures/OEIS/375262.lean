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

open scoped ArithmeticFunction.sigma

/-!
# OEIS A375262

It is conjectured that the range of the function $f(m) = \sigma(m)/\phi(m)$ covers all rational
numbers $r \geq 1$, where $\sigma(m)$ is the sum of divisors function and $\phi(m)$ is Euler's
totient function.

*References:*
- [OEIS A375262](https://oeis.org/A375262)
-/

@[expose] public section

namespace OeisA375262

/-- The conjecture states that for any rational number $r \geq 1$, there exists a positive integer
$m$ such that $\sigma(m)/\phi(m) = r$. -/
@[category research open, AMS 11]
theorem sigma_div_totient_surjective_rationals :
    ∀ r : Rat, 1 ≤ r → ∃ m : Nat, 0 < m ∧ (σ 1 m : Rat) / (Nat.totient m : Rat) = r := by
  sorry

end OeisA375262
