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
# OEIS A065657

Let $S_r$ be the set of $r$-digit positive integers $m$ minimizing
$|m / \varphi(m) - \phi|$ among all $r$-digit positive integers, where $\varphi$ is
Euler's totient function and $\phi = (1 + \sqrt{5}) / 2$ is the golden ratio.
It is conjectured that for every $r \geq 1$, any two members of $S_r$ have the same
set of prime factors, and every member of $S_r$ is divisible by $3$.

*References:*
- [OEIS A065657](https://oeis.org/A065657).
-/

@[expose] public section

namespace OeisA065657

/-- The set of `r`-digit positive integers `m` minimizing
`|(m : ℝ) / Nat.totient m - Real.goldenRatio|` among all `r`-digit positive integers. -/
def minimizers (r : ℕ) : Set ℕ :=
  {m | 10 ^ (r - 1) ≤ m ∧ m < 10 ^ r ∧
    ∀ k : ℕ, 10 ^ (r - 1) ≤ k → k < 10 ^ r →
      |(m : ℝ) / Nat.totient m - Real.goldenRatio| ≤ |(k : ℝ) / Nat.totient k - Real.goldenRatio|}

/-- For every `r ≥ 1`, any two members of `minimizers r` have equal `Nat.primeFactors`, and every
member of `minimizers r` is divisible by `3`. -/
@[category research open, AMS 11]
theorem oeis_a065657 :
    ∀ r : ℕ, 1 ≤ r →
      (∀ m ∈ minimizers r, ∀ n ∈ minimizers r, m.primeFactors = n.primeFactors) ∧
      (∀ m ∈ minimizers r, 3 ∣ m) := by
  sorry

end OeisA065657
