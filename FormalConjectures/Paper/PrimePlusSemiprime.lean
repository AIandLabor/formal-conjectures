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
# Sum of prime and semiprime conjecture

by Geoffrey Marnell

Every even number greater than `10` can be represented as the sum of an odd prime and an odd semiprime.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/sum_of_prime_and_semiprime_conjecture)
-/

@[expose] public section

namespace PrimePlusSemiprime

/--
**Sum of prime and semiprime conjecture.**

Every even natural number greater than `10` is the sum of an odd prime and an odd semiprime.
-/
@[category research open, AMS 11]
theorem prime_plus_semiprime :
    ∀ n : ℕ, Even n → 10 < n →
      ∃ p s : ℕ, p.Prime ∧ Odd p ∧ s.IsSemiprime ∧ Odd s ∧ n = p + s := by
  sorry

/-- `9` is an odd semiprime. -/
@[category test, AMS 11]
theorem nine_semiprime : Nat.IsSemiprime 9 ∧ Odd 9 := by
  constructor
  · exact Nat.prime_three.mul_isAlmostPrime_two Nat.prime_three
  · decide

/-- `12 = 3 + 9`. -/
@[category test, AMS 11]
theorem twelve_eq : 12 = 3 + 9 := by
  norm_num

/-- `3` is an odd prime. -/
@[category test, AMS 11]
theorem three_odd_prime : Nat.Prime 3 ∧ Odd 3 := by
  exact ⟨Nat.prime_three, by decide⟩

end PrimePlusSemiprime
