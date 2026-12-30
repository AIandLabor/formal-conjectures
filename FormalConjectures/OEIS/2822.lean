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
# OEIS A002822

Numbers `m` such that `6m-1` and `6m+1` are twin primes. The sequence includes values
such as 1, 2, 3, 5, 7, 10, 12, 17, 18, 23.

It is conjectured that for every positive integer `k`, there is at least one number `m`
in the sequence such that `5k ≤ m ≤ 7k`. If true, this implies the
Twin Prime Conjecture.

*References:*
- [OEIS A002822](https://oeis.org/A002822)
-/

@[expose] public section

namespace OeisA002822

/-- Predicate for membership in the OEIS A002822 sequence: `6m-1` and `6m+1` are primes. -/
def is_in_a002822 (m : ℕ) : Prop :=
  m ≥ 1 ∧ Nat.Prime (6 * m - 1) ∧ Nat.Prime (6 * m + 1)

/--
The conjecture that for every positive integer `k`, there exists `m` in the sequence
such that `5k ≤ m ≤ 7k`.
-/
@[category research open, AMS 11]
theorem twin_prime_conjecture_interval_version :
    ∀ k : ℕ, k ≥ 1 → ∃ m, 5 * k ≤ m ∧ m ≤ 7 * k ∧ is_in_a002822 m := by
  sorry

end OeisA002822
