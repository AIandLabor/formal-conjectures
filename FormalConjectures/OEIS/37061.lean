/-
Copyright 2024 The Formal Conjectures Authors.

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
# OEIS A037061

The sequence $a(n)$ is the smallest prime whose decimal representation contains exactly $n$ digits
equal to 4. For $n \geq 1$, it is conjectured that $a(n)$ is obtained from the number consisting
of $n+1$ digits 4 followed by a 0, by changing the final 0 to some $b$ with $1 \leq b \leq 9$
and replacing exactly one of the $n+1$ digits 4 by a digit in $\{0, 1, 2, 3\}$.

*References:*
- [OEIS A037061](https://oeis.org/A037061).
-/

@[expose] public section

namespace OeisA037061

open BigOperators

/-- For $n \ge 1$, the smallest prime $a(n)$ whose decimal representation contains exactly $n$ 
digits equal to 4 is obtained from the number consisting of $n+1$ digits 4 followed by a 0, 
by changing the final 0 to some $b \in \{1, \dots, 9\}$ and replacing exactly one of the $n+1$ 
digits 4 by a digit $c \in \{0, 1, 2, 3\}$. -/
@[category research open, AMS 11]
theorem oeis_A037061_conjecture :
    ∀ n : ℕ, 1 ≤ n →
      ∃ p, Nat.Prime p ∧ (Nat.digits 10 p).count 4 = n ∧
      (∀ m < p, Nat.Prime m → (Nat.digits 10 m).count 4 ≠ n) ∧
      ∃ b k c,
        (1 ≤ b ∧ b ≤ 9) ∧ (1 ≤ k ∧ k ≤ n + 1) ∧ (c ≤ 3) ∧
        p = (∑ j ∈ Finset.range (n + 1), 4 * 10 ^ (j + 1)) - 4 * 10 ^ k + c * 10 ^ k + b := by
  sorry

/-- Test for n = 1: a(1) = 41. -/
@[category test, AMS 11]
theorem example_one :
    ∃ p, Nat.Prime p ∧ (Nat.digits 10 p).count 4 = 1 ∧
    (∀ m < p, Nat.Prime m → (Nat.digits 10 m).count 4 ≠ 1) ∧
    ∃ b k c,
      (1 ≤ b ∧ b ≤ 9) ∧ (1 ≤ k ∧ k ≤ 1 + 1) ∧ (c ≤ 3) ∧
      p = (∑ j ∈ Finset.range (1 + 1), 4 * 10 ^ (j + 1)) - 4 * 10 ^ k + c * 10 ^ k + b := by
  use 41
  constructor; decide
  constructor; decide
  constructor
  · intro m hm hpm
    revert m hm hpm
    decide
  · use 1, 2, 0
    decide

end OeisA037061
