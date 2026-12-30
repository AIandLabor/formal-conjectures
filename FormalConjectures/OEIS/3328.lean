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
# OEIS A003328

OEIS A003328 lists the positive integers that are sums of five positive cubes.
M. F. Hasler asked whether $2243453$, the last term of OEIS A048927, is large enough that
every larger integer is a sum of five positive cubes.

*References:*
- [OEIS A003328](https://oeis.org/A003328)
-/

@[expose] public section

namespace OeisA003328

/-- A positive integer is a sum of five positive cubes. -/
def IsSumOfFivePositiveCubes (n : ℕ) : Prop :=
  ∃ a b c d e : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ e ∧
    n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 + e ^ 3

/-- Is every integer greater than $2243453$ a sum of five positive cubes? -/
@[category research open, AMS 11]
theorem five_positive_cubes_above_2243453 :
    ∀ n : ℕ, 2243453 < n → IsSumOfFivePositiveCubes n := by
  sorry

end OeisA003328
