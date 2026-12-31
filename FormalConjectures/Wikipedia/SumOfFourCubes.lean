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

/-! # Sum of four cubes

The sum of four cubes problem asks whether every integer is the sum of four cubes of integers.
Negative cubes are allowed.

*References:*
* [Wikipedia: Sum of four cubes problem](https://en.wikipedia.org/wiki/Sum_of_four_cubes_problem)
* [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
-/

@[expose] public section

namespace SumOfFourCubes

/-- `29 = 3 ^ 3 + 1 ^ 3 + 1 ^ 3 + 0 ^ 3`. -/
@[category test, AMS 11]
theorem twenty_nine_eq_sum_four_cubes : (29 : ℤ) = 3 ^ 3 + 1 ^ 3 + 1 ^ 3 + 0 ^ 3 := by
  decide

/-- Can every integer be written as a sum of four perfect cubes? -/
@[category research open, AMS 11]
theorem every_integer_sum_of_four_cubes :
    ∀ n : ℤ, ∃ a b c d : ℤ, n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 := by
  sorry

end SumOfFourCubes
