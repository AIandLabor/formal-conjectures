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
# OEIS A176494

This module formalizes a conjecture related to OEIS A176494. The sequence a(n)
is the smallest $m \geq 1$ such that $|2^m - p_n|$ is prime. The conjecture
states that for every odd prime $p$, the set $\{|2^m - p| : m \geq 1\}$ contains
at least one prime.

*References:*
- [OEIS A176494](https://oeis.org/A176494)
-/

@[expose] public section

namespace OeisA176494

/-- For every odd prime $p$, there exists a natural number $m \geq 1$ such that
$|2^m - p|$ is a prime number. -/
@[category research open, AMS 11]
theorem conjecture_existence_of_prime_difference :
    ∀ p : ℕ, Nat.Prime p → p ≠ 2 →
      ∃ m : ℕ, 1 ≤ m ∧ Nat.Prime (Int.natAbs (2 ^ m - p)) := by
  sorry

/-- Verification for $p=3$: $|2^2 - 3| = 1$ (not prime), $|2^1 - 3| = 1$ (not prime),
$|2^3 - 3| = 5$ (prime). So $m=3$ works. -/
@[category test, AMS 11]
theorem test_three :
    ∃ m : ℕ, 1 ≤ m ∧ Nat.Prime (Int.natAbs ((2:ℤ)^m - 3)) := by
  use 3
  constructor
  · norm_num
  · norm_num

/-- Verification for $p=5$: $|2^1 - 5| = 3$ (prime). So $m=1$ works. -/
@[category test, AMS 11]
theorem test_five :
    ∃ m : ℕ, 1 ≤ m ∧ Nat.Prime (Int.natAbs ((2:ℤ)^m - 5)) := by
  use 1
  constructor
  · norm_num
  · norm_num

end OeisA176494
