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
# OEIS A349876

The function $a(n)$ is defined such that if $n$ is divisible by 3, $a(n) = n$.
Otherwise, if $n = 3k + r$ with $r \in \{1, 2\}$, $a(n) = a(5k + r + 3)$.
It is conjectured that the function is total, meaning that for any $n \in \mathbb{N}$,
iterating the transformation $T(n) = 5(n/3) + r + 3$ (where $r = n \pmod 3$) 
will eventually reach a multiple of 3.

*References:*
- [OEIS A349876](https://oeis.org/A349876)
-/

@[expose] public section

namespace OeisA349876

/-- The transformation step for the A349876 sequence. -/
def T (n : ℕ) : ℕ :=
  if n % 3 = 0 then n
  else 5 * (n / 3) + (n % 3) + 3

/-- 
Conjecture that for every natural number $n$, the iterates of the transformation $T$
eventually reach a multiple of 3.
-/
@[category research open, AMS 11]
theorem reaches_multiple_of_three : ∀ n : ℕ, ∃ i : ℕ, (T^[i] n) % 3 = 0 := by
  sorry

/-- Test that T(1) reaches a multiple of 3. -/
@[category test, AMS 11]
theorem test_one : (T^[2] 1) % 3 = 0 := by
  -- T(1) = 5*(1/3) + 1 + 3 = 0 + 4 = 4. 4 % 3 = 1.
  -- T(4) = 5*(4/3) + (4%3) + 3 = 5*1 + 1 + 3 = 9. 9 % 3 = 0.
  rfl

end OeisA349876
