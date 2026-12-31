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
# Length of finite Pierce expansions

by Jeffrey O. Shallit

Let `a > b > 0` be integers. Set `b₁ = b` and `bᵢ₊₁ = a mod bᵢ`. Eventually `bₙ₊₁ = 0`; put `P(a, b) = n`.
Prove or disprove: `P(a, b) = O((log a)²)`.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/a_discrete_iteration_related_to_pierce_expansions)
-/

@[expose] public section

namespace PierceExpansionLength

/-- The number of nonzero terms in the iteration `b₁ = b`, `bᵢ₊₁ = a mod bᵢ`, until the remainder is zero. -/
def pierceLength (a b : ℕ) : ℕ :=
  if h : b = 0 then 0
  else pierceLength a (a % b) + 1
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

/--
**Length of finite Pierce expansions.**

There is a constant `C` such that for all integers `a > b > 0`, the length `P(a, b)` is at most `C (log a)²`.
-/ 
@[category research open, AMS 11]
theorem pierce_expansion_length :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < b → b < a →
      (pierceLength a b : ℝ) ≤ C * (Real.log a) ^ 2 := by
  sorry

/-- The example `P(35, 22) = 7`. -/
@[category test, AMS 11]
theorem pierce_length_35_22 : pierceLength 35 22 = 7 := by
  simp [pierceLength]

/-- If `b` divides `a`, the iteration stops after one step. -/
@[category test, AMS 11]
theorem pierce_length_dvd : pierceLength 12 3 = 1 := by
  simp [pierceLength]

/-- The length is positive when the starting remainder is positive. -/
@[category test, AMS 11]
theorem pierce_length_pos : 0 < pierceLength 5 2 := by
  simp [pierceLength]

end PierceExpansionLength
