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
# OEIS A096335

Let $f(n) = n + \tau(n)$, where $\tau(n)$ is the number of divisors of $n$.
It is conjectured that for any positive integer starting value $n$, the
trajectory of $n$ under iteration of $f$ will eventually join the trajectory
starting at 1.

*References:*
- [OEIS A096335](https://oeis.org/A096335)
-/

@[expose] public section

namespace OeisA096335

/-- The function $f(n) = n + \tau(n)$, where $\tau(n)$ is the number of divisors of $n$. -/
def f (n : ℕ) : ℕ := n + (Nat.divisors n).card

/-- 
Conjecture: For any positive integer $n$, there exist $i, j$ such that 
the $i$-th iteration of $f$ starting at $n$ equals the $j$-th iteration 
of $f$ starting at $1$.
-/
@[category research open, AMS 11]
theorem trajectories_merge : ∀ n : ℕ, 0 < n → ∃ i j : ℕ, (f^[i] n) = (f^[j] 1) := by
  sorry

end OeisA096335
