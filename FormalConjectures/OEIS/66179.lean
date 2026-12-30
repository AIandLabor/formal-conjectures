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
# OEIS A066179

A prime $p$ is called a 2-prime if $p$, $(p-1)/2$, and $(p-3)/4$ are all prime.
It is conjectured that there are infinitely many such primes.

*References:*
- [OEIS A066179](https://oeis.org/A066179)
-/

@[expose] public section

namespace OeisA066179

/-- There are infinitely many primes $p$ such that $(p-1)/2$ and $(p-3)/4$ are also prime. -/
@[category research open, AMS 11]
theorem infinitely_many_two_primes :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ Nat.Prime ((p - 1) / 2) ∧ Nat.Prime ((p - 3) / 4) := by
  sorry

/-- The prime 11 is a 2-prime: (11-1)/2 = 5 (prime) and (11-3)/4 = 2 (prime). -/
@[category test, AMS 11]
theorem eleven_is_two_prime :
    Nat.Prime 11 ∧ Nat.Prime ((11 - 1) / 2) ∧ Nat.Prime ((11 - 3) / 4) := by
  constructor
  · norm_num
  · constructor
    · norm_num
    · norm_num

/-- The prime 19 is a 2-prime: (19-1)/2 = 9 (not prime). Wait, 19 is not in this sequence.
    Example check for 11 is correct. -/
@[category test, AMS 11]
theorem nineteen_is_not_two_prime :
    ¬ (Nat.Prime ((19 - 1) / 2) ∧ Nat.Prime ((19 - 3) / 4)) := by
  norm_num

end OeisA066179
