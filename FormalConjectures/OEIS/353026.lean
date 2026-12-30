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
# OEIS A353026

The sequence $a(n)$ is defined by $a(1) = 1, a(2) = 2$. For $n > 2$, $a(n)$ is the smallest 
positive number not yet in the sequence that is a multiple of `spfMinExp(a(n-1))`. 
`spfMinExp(m)` is the smallest prime $p$ such that $p|m$ and $m.factorization(p)$ 
is the minimum exponent among all prime factors of $m$. 

It is conjectured that this sequence is a permutation of the positive integers.

*References:*
- [OEIS A353026](https://oeis.org/A353026)
-/

@[expose] public section

namespace OeisA353026

/-- The smallest prime factor of $m$ whose exponent is minimal among the prime factors of $m$,
with value $1$ when $m \le 1$ (OEIS A067695). -/
def spfMinExp (m : ℕ) : ℕ :=
  if m ≤ 1 then 1
  else
    let ps := m.primeFactorsList.dedup
    let minExp := (ps.map fun p => m.factorization p).min?.getD 0
    (ps.filter fun p => m.factorization p = minExp).min?.getD 1

/-- A sequence `a`, indexed from $1$, follows OEIS A353026: $a(1) = 1$, $a(2) = 2$, and for
$n > 2$, $a(n)$ is the smallest positive integer that has not appeared earlier and is a multiple
of the smallest prime factor of minimal exponent of $a(n-1)$. -/
def Follows (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧
  ∀ n : ℕ, 3 ≤ n →
    0 < a n ∧
    (∀ m : ℕ, 1 ≤ m → m < n → a m ≠ a n) ∧
    spfMinExp (a (n - 1)) ∣ a n ∧
    ∀ k : ℕ, 0 < k → (∀ m : ℕ, 1 ≤ m → m < n → a m ≠ k) →
      spfMinExp (a (n - 1)) ∣ k → a n ≤ k

/-- OEIS A353026 is conjectured to be a permutation of the positive integers. -/
@[category research open, AMS 11]
theorem conjecture_is_permutation :
    ∃ a : ℕ → ℕ, Follows a ∧ Set.BijOn a {n : ℕ | 0 < n} {m : ℕ | 0 < m} := by
  sorry

end OeisA353026
