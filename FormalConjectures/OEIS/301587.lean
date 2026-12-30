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
# OEIS A301587

Positive integers $m$ such that whenever $n$ is in the range of the Euler totient function,
so is $m \cdot n$. It is conjectured that if $m$ is a nontotient number, then there exists
a totient number $n > 1$ such that $m \cdot n$ is a nontotient.

*References:*
- [OEIS A301587](https://oeis.org/A301587)
-/

@[expose] public section

namespace OeisA301587

/-- Predicate checking if a natural number is in the range of Euler's totient function. -/
def IsTotient (n : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ Nat.totient k = n

/-- Conjecture: If $m$ is not in the range of the totient function, there exists a totient
number $n > 1$ such that $m \cdot n$ is also not in the range of the totient function. -/
@[category research open, AMS 11]
theorem nontotient_multiple :
    ∀ m : ℕ, 0 < m → ¬ IsTotient m → ∃ n : ℕ, 1 < n ∧ IsTotient n ∧ ¬ IsTotient (m * n) := by
  sorry

/-- Verify that 1 is a totient number (since φ(1) = 1 and φ(2) = 1). -/
@[category test, AMS 11]
theorem one_is_totient : IsTotient 1 := by
  use 1
  simp [Nat.totient_one]

/-- Verify that 2 is a totient number (φ(3) = 2, φ(4) = 2, φ(6) = 2). -/
@[category test, AMS 11]
theorem two_is_totient : IsTotient 2 := by
  use 3
  decide

end OeisA301587
