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
# OEIS A318970

OEIS A318970 is defined by `a(1) = 3` and `a(n + 1) = 2^(a(n) - 1) + 5`. It is known that `a(n)`
divides `a(n + 1)` for `n ≤ 4`, but it is unknown whether this divisibility holds for larger `n`.

*References:*
- [OEIS A318970](https://oeis.org/A318970)
-/

@[expose] public section

namespace OeisA318970

/-- OEIS A318970, indexed from `1`: `a(1) = 3` and `a(n + 1) = 2^(a(n) - 1) + 5`. The value at the
unused index `0` is `0`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | n + 1 => 2 ^ (a n - 1) + 5

/-- It is unknown whether `a(n)` divides `a(n + 1)` for every `n ≥ 1`. -/
@[category research open, AMS 11]
theorem divides_next : ∀ n : ℕ, 1 ≤ n → a n ∣ a (n + 1) := by
  sorry

end OeisA318970
