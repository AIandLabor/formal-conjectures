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
# OEIS A167535

Primes which are the concatenation of two squares in decimal notation.
It is not known whether this sequence is infinite.

*References:*
- [OEIS A167535](https://oeis.org/A167535)
-/

@[expose] public section

namespace OeisA167535

/--
`p` is the decimal concatenation of two squares if `p = a ^ 2 * 10 ^ d + b ^ 2`,
where `b ^ 2` has exactly `d` decimal digits and `d ≥ 1`, so the second square
is written without leading zeros.
-/
def IsConcatenationOfTwoSquares (p : ℕ) : Prop :=
  ∃ a b d : ℕ, 1 ≤ d ∧ 10 ^ (d - 1) ≤ b ^ 2 ∧ b ^ 2 < 10 ^ d ∧ p = a ^ 2 * 10 ^ d + b ^ 2

/-- It is not known whether infinitely many primes are decimal concatenations of two squares. -/
@[category research open, AMS 11]
theorem infinitely_many_primes_concatenation_of_two_squares :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ IsConcatenationOfTwoSquares p := by
  sorry

end OeisA167535
