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
# OEIS A272930

Let $\sigma(k)$ denote the sum of divisors of $k$. It is conjectured that for
every positive integer $n$, there exists a positive integer $k$ such that
$\sigma(\sigma(k)) = n \cdot k$.

*References:*
- [OEIS A272930](https://oeis.org/A272930)
-/

@[expose] public section

namespace OeisA272930

open scoped ArithmeticFunction.sigma

/-- For every positive integer $n$, there exists a positive integer $k$
such that $\sigma(\sigma(k)) = n \cdot k$. -/
@[category research open, AMS 11]
theorem exists_sigma_sigma_eq_mul : ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ σ 1 (σ 1 k) = n * k := by
  sorry

/-- A test case verifying the property for $n=6$.
$\sigma(\sigma(42)) = \sigma(96) = 252 = 6 \times 42$. -/
@[category test, AMS 11]
theorem test_a_six : ∃ k : ℕ, 0 < k ∧ σ 1 (σ 1 k) = 6 * k := by
  use 42
  constructor
  · norm_num
  · 
    -- 42 = 2 * 3 * 7, sigma(42) = (1+2)(1+3)(1+7) = 3 * 4 * 8 = 96
    -- sigma(96) = sigma(32 * 3) = (2^6 - 1) * (1+3) = 63 * 4 = 252
    -- 6 * 42 = 252
    decide

end OeisA272930
