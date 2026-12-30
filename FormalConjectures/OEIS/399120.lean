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
# OEIS A399120

Let $v_3(m)$ be the exponent of the highest power of 3 dividing $m$. Define the map
$T(k) = (4k - r) / 3^{v_3(4k - r)}$ where $r = 1$ if $k \equiv 1 \pmod 3$ and $r = 2$ if
$k \equiv 2 \pmod 3$. It is conjectured that every positive integer $k$ not divisible by 3
eventually enters a cycle under iteration of $T$.

*References:*
- [OEIS A399120](https://oeis.org/A399120)
-/

@[expose] public section

namespace OeisA399120

/-- The map $T$ defined on positive integers $k$ not divisible by 3. -/
def T (k : ℕ) : ℕ :=
  let m := if k % 3 = 1 then 4 * k - 1 else 4 * k - 2
  m / 3 ^ (padicValNat 3 m)

/-- The conjecture that every orbit of $T$ eventually repeats a value. -/
@[category research open, AMS 11]
theorem eventually_repeats : ∀ k : ℕ, 0 < k → ¬ 3 ∣ k → ∃ i j : ℕ, i < j ∧ (T^[i] k = T^[j] k) := by
  sorry

end OeisA399120
