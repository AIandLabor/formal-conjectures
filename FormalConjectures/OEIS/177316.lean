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
# OEIS A177316

Let $A(n)$ be the number of permutations of the multiset consisting of $n$ copies of each of
the numbers $\{1, 2, 3, 4\}$, such that the absolute difference between consecutive terms
is at most 1. It is conjectured that for all $n \geq 1$, $k \geq 1$ and primes $p \geq 5$,
$A(n \cdot p^k) \equiv A(n \cdot p^{k-1}) \pmod{p^{3k}}$.

*References:*
- [OEIS A177316](https://oeis.org/A177316)
-/

@[expose] public section

namespace OeisA177316

/-- Whether `l` uses each of $1, 2, 3, 4$ exactly $n$ times and consecutive entries
differ by at most $1$. -/
def isGood (n : ℕ) (l : List ℕ) : Bool :=
  l.length == 4 * n &&
  (List.range (l.length - 1)).all (fun i =>
    ((l.getD (i + 1) 0 : ℤ) - (l.getD i 0 : ℤ)).natAbs ≤ 1) &&
  l.count 1 == n && l.count 2 == n && l.count 3 == n && l.count 4 == n

/-- The set of distinct lists of length $4n$ consisting of $n$ copies of each of $\{1, 2, 3, 4\}$
with adjacent differences at most $1$. -/
def valid_lists (n : ℕ) : Finset (List ℕ) :=
  let multis := List.replicate n 1 ++ List.replicate n 2 ++
    List.replicate n 3 ++ List.replicate n 4
  ((List.permutations multis).filter (isGood n)).toFinset

/-- The number $A(n)$ of such permutations. -/
def A (n : ℕ) : ℕ := (valid_lists n).card

/-- Conjecture that $A(n \cdot p^k) \equiv A(n \cdot p^{k-1}) \pmod{p^{3k}}$ for $p \geq 5$. -/
@[category research open, AMS 5]
theorem conjecture_oeis_a177316 :
    ∀ n k : ℕ, ∀ p : ℕ, n ≥ 1 → k ≥ 1 → p.Prime → p ≥ 5 →
      A (n * p ^ k) ≡ A (n * p ^ (k - 1)) [MOD p ^ (3 * k)] := by
  sorry

end OeisA177316
