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

/-! # Newman–Shanks–Williams primes

The Newman–Shanks–Williams numbers are defined by `S 0 = 1`, `S 1 = 7` and
`S (n + 2) = 6 * S (n + 1) - S n`. A Newman–Shanks–Williams prime is a prime
Newman–Shanks–Williams number. It is not known whether there are infinitely many of them.

*References:*
* [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
* [OEIS A002315](https://oeis.org/A002315)
* [OEIS A088165](https://oeis.org/A088165)
-/

@[expose] public section

namespace NewmanShanksWilliamsPrimes

/-- The Newman–Shanks–Williams numbers: `S 0 = 1`, `S 1 = 7`, and
`S (n + 2) = 6 * S (n + 1) - S n`. -/
def nsw : ℕ → ℕ
  | 0 => 1
  | 1 => 7
  | n + 2 => 6 * nsw (n + 1) - nsw n

/-- A **Newman–Shanks–Williams prime** is a prime Newman–Shanks–Williams number. -/
def IsNSWPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, p = nsw n

/-- `7` is a Newman–Shanks–Williams prime. -/
@[category test, AMS 11]
theorem isNSWPrime_seven : IsNSWPrime 7 :=
  ⟨by decide, 1, rfl⟩

/-- `S 2 = 41`, which is prime. -/
@[category test, AMS 11]
theorem isNSWPrime_forty_one : IsNSWPrime 41 :=
  ⟨by decide, 2, by decide⟩

/-- Are there infinitely many Newman–Shanks–Williams primes? -/
@[category research open, AMS 11]
theorem infinitely_many_nsw_primes : {p : ℕ | IsNSWPrime p}.Infinite := by
  sorry

end NewmanShanksWilliamsPrimes
