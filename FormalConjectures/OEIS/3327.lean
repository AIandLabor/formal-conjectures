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
# OEIS A003327

Numbers that are the sum of 4 positive cubes in 1 or more ways.
It is conjectured that every number greater than 7373170279850 is in this sequence.

*References:*
- [OEIS A003327](https://oeis.org/A003327)
-/

@[expose] public section

namespace OeisA003327

/--
Every integer greater than 7373170279850 can be expressed as the sum of
four positive integer cubes.
-/
@[category research open, AMS 11]
theorem oeis_a003327 :
    ∀ n : ℕ, 7373170279850 < n →
      ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 := by
  sorry

/-- The number 4 can be represented as the sum of four positive cubes. -/
@[category test, AMS 11]
theorem four_is_sum_of_four_cubes :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 4 = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 := by
  use 1, 1, 1, 1
  exact ⟨Nat.one_pos, Nat.one_pos, Nat.one_pos, Nat.one_pos, rfl⟩

end OeisA003327
