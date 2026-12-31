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

/-! # Kynea primes

A *Kynea number* is a number of the form `(2 ^ n + 1) ^ 2 - 2 = 4 ^ n + 2 ^ (n + 1) - 1`.
A Kynea number that is prime is called a *Kynea prime*. It is not known whether there are
infinitely many Kynea primes.

*References:*
* [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
* [OEIS A091514](https://oeis.org/A091514)
* [OEIS A093069](https://oeis.org/A093069)
-/

@[expose] public section

namespace KyneaPrimes

/-- A **Kynea prime** is a prime number of the form `(2 ^ n + 1) ^ 2 - 2`. -/
def IsKyneaPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, p = (2 ^ n + 1) ^ 2 - 2

/-- `2 = (2 ^ 0 + 1) ^ 2 - 2` is a Kynea prime. -/
@[category test, AMS 11]
theorem isKyneaPrime_two : IsKyneaPrime 2 :=
  ⟨by decide, 0, by decide⟩

/-- `7 = (2 ^ 1 + 1) ^ 2 - 2` is a Kynea prime. -/
@[category test, AMS 11]
theorem isKyneaPrime_seven : IsKyneaPrime 7 :=
  ⟨by decide, 1, by decide⟩

/-- Are there infinitely many Kynea primes? -/
@[category research open, AMS 11]
theorem infinitely_many_kynea_primes : {p : ℕ | IsKyneaPrime p}.Infinite := by
  sorry

end KyneaPrimes
