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
# OEIS A069942

A picture-perfect number (ppn) is an integer $n > 1$ whose decimal reversal equals the sum of
the reversals of its proper divisors.

Mark Ganson conjectured that every picture-perfect number is divisible by 3.

*References:*
- [OEIS A069942](https://oeis.org/A069942)
-/

@[expose] public section

namespace OeisA069942

/-- Reversal of the decimal digits of `n` (with leading zeros discarded). -/
def rev (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- A natural number `n` is picture-perfect if `n > 1` and the reversal of `n`
equals the sum of the reversals of the proper divisors of `n`. -/
def IsPicturePerfect (n : ℕ) : Prop :=
  1 < n ∧ rev n = ∑ d ∈ (Nat.divisors n).filter (fun d => d < n), rev d

/-- Mark Ganson's conjecture: every picture-perfect number is divisible by 3. -/
@[category research open, AMS 11]
theorem oeis_A069942 :
    ∀ n : ℕ, IsPicturePerfect n → 3 ∣ n := by
  sorry

end OeisA069942
