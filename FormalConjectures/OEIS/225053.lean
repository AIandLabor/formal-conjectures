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
# OEIS A225053

The sequence A225053 is defined by the second terms of the continued fraction
expansions of the power towers $e, e^e, e^{e^e}, \dots$. It is conjectured
that none of these values are integers.

*References:*
- [OEIS A225053](https://oeis.org/A225053)
-/

@[expose] public section

namespace OeisA225053

/-- Define the power tower of $e$ of height $n$.
We define $T_1 = e$ and $T_{n+1} = e^{T_n}$. -/
noncomputable def tower : ℕ → ℝ
  | 0     => Real.exp 1
  | n + 1 => Real.exp (tower n)

/-- The conjecture states that for all $n$, the power tower of $e$
of height $n$ is not an integer. -/
@[category research open, AMS 11]
theorem conjecture_tower_not_integer :
    ∀ n : ℕ, ¬ ∃ (z : ℤ), tower n = (z : ℝ) := by
  sorry

end OeisA225053
