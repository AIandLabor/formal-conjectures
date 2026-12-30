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
# OEIS A048161

Primes $p$ such that $q = (p^2 + 1)/2$ is also a prime. These correspond to the hypotenuse
and one leg of an integral right triangle $(p, (p^2-1)/2, (p^2+1)/2)$. It is conjectured
that there are infinitely many such primes.

*References:*
- [OEIS A048161](https://oeis.org/A048161)
-/

@[expose] public section

namespace OeisA048161

/-- There exist infinitely many primes $p$ such that $(p^2 + 1)/2$ is also prime. -/
@[category research open, AMS 11]
theorem infinitely_many_primes_of_form :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ Nat.Prime ((p^2 + 1) / 2) := by
  sorry

/-- The prime $3$ satisfies $(3^2 + 1)/2 = 5$, which is prime. -/
@[category test, AMS 11]
theorem test_p_is_3 : Nat.Prime 3 ∧ Nat.Prime ((3^2 + 1) / 2) := by
  norm_num

/-- The prime $11$ satisfies $(11^2 + 1)/2 = 61$, which is prime. -/
@[category test, AMS 11]
theorem test_p_is_11 : Nat.Prime 11 ∧ Nat.Prime ((11^2 + 1) / 2) := by
  norm_num

end OeisA048161
