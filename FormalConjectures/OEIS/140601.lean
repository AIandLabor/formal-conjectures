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
# OEIS A140601

Values of $m$ such that $\binom{m}{a} + \binom{m}{b}$ divides $\binom{m}{a+b}$ for some distinct
nonnegative integers $a$ and $b$ with $a + b \leq m$. It is conjectured that there are infinitely
many such terms.

*References:*
- [OEIS A140601](https://oeis.org/A140601)
-/

@[expose] public section

namespace OeisA140601

/--
There are infinitely many positive integers $m$ such that there exist distinct nonnegative
integers $a$ and $b$ satisfying $a + b \leq m$ and $(\binom{m}{a} + \binom{m}{b}) \mid \binom{m}{a+b}$.
-/
@[category research open, AMS 11]
theorem oeis_a140601_infinitely_many :
    ∀ N : ℕ, ∃ m a b : ℕ, N < m ∧ a ≠ b ∧ a + b ≤ m ∧
      (Nat.choose m a + Nat.choose m b) ∣ Nat.choose m (a + b) := by
  sorry

end OeisA140601
