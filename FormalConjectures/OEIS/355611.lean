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
# OEIS A355611

Let $a(0) = 0$. For $n > 0$, $a(n)$ is the smallest positive integer not in $\{a(0), \dots, a(n-1)\}$
such that the binary representation of $|a(n) - a(n-1)|$ is not a contiguous sublist of the
concatenation of the binary representations of $a(0), \dots, a(n-1)$. It is conjectured that $a$ is
a permutation of the natural numbers.

*References:*
- [OEIS A355611](https://oeis.org/A355611)
-/

@[expose] public section

namespace OeisA355611

/-- Binary digits of $n$, most significant digit first. The number $0$ is written as $[0]$. -/
def binaryDigits (n : ℕ) : List ℕ :=
  if n = 0 then [0] else (Nat.digits 2 n).reverse

/-- Concatenation of the binary representations of the entries of a list, in order. -/
def concatBinary (l : List ℕ) : List ℕ :=
  l.flatMap binaryDigits

/-- Whether `needle` occurs as a contiguous block inside `hay`. -/
def isInfix (needle hay : List ℕ) : Prop :=
  ∃ pre suf : List ℕ, hay = pre ++ needle ++ suf

/-- A sequence `a`, indexed from $0$, follows OEIS A355611: $a(0) = 0$, and for $n > 0$,
$a(n)$ is the smallest positive integer not occurring earlier such that the binary representation
of $|a(n) - a(n-1)|$ does not occur as a contiguous substring of the concatenation of the binary
representations of $a(0), \dots, a(n-1)$. -/
def Follows (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧
  ∀ n : ℕ, 1 ≤ n →
    0 < a n ∧
    (∀ m : ℕ, m < n → a m ≠ a n) ∧
    ¬ isInfix (binaryDigits (Nat.dist (a n) (a (n - 1))))
        (concatBinary ((List.range n).map a)) ∧
    ∀ k : ℕ, 0 < k → (∀ m : ℕ, m < n → a m ≠ k) →
      ¬ isInfix (binaryDigits (Nat.dist k (a (n - 1))))
          (concatBinary ((List.range n).map a)) →
      a n ≤ k

/-- OEIS A355611 is conjectured to be a permutation of the nonnegative integers. -/
@[category research open, AMS 5 11]
theorem oeis_a355611_is_permutation :
    ∃ a : ℕ → ℕ, Follows a ∧ Function.Bijective a := by
  sorry

end OeisA355611
