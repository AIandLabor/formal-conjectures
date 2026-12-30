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
# OEIS A352976

The sequence A352976 is defined by $a(1) = 1$, $a(2) = 2$, and for $n > 2$, $a(n)$ is the smallest
positive integer not appearing in $\{a(1), \dots, a(n-1)\}$ such that $\gcd(a(n), \max(a(n-2),
a(n-1))) > 1$. It is conjectured that this sequence is a permutation of the positive integers.

*References:*
- [OEIS A352976](https://oeis.org/A352976)
-/

@[expose] public section

namespace OeisA352976

/-- Predicate characterizing the sequence $a(n)$ defined in OEIS A352976. -/
def Follows (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ ∀ n : ℕ, 3 ≤ n →
    0 < a n ∧
    (∀ m : ℕ, 1 ≤ m → m < n → a m ≠ a n) ∧
    1 < Nat.gcd (a n) (max (a (n - 2)) (a (n - 1))) ∧
    ∀ k : ℕ, 0 < k → (∀ m : ℕ, 1 ≤ m → m < n → a m ≠ k) →
      1 < Nat.gcd k (max (a (n - 2)) (a (n - 1))) → a n ≤ k

/-- The sequence $a(n)$ is a permutation of the positive integers. -/
@[category research open, AMS 11]
theorem conjecture_is_permutation : ∃ a : ℕ → ℕ, Follows a ∧ Set.BijOn a {n | 0 < n} {m | 0 < m} :=
  by sorry

end OeisA352976
