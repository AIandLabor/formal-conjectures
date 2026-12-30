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
# OEIS A089587

For $n > 2$ and $0 < k < n$, let $count(n, k)$ be the number of $m$ with $1 \leq m \leq n-1$ such
that $(k^m \pmod n) > (k^{m+1} \pmod n)$. Let $a(n)$ be the smallest $k \in \{1, \dots, n-1\}$
maximizing $count(n, k)$. It is conjectured that $a(n) = 2$ only when $n$ is a Fermat number
$2^{2^j} + 1$.

*References:*
- [OEIS A089587](https://oeis.org/A089587)
-/

@[expose] public section

namespace OeisA089587

/-- Number of $m \in \{1, \dots, n-1\}$ such that $(k^m \pmod n) > (k^{m+1} \pmod n)$. -/
def count (n k : ℕ) : ℕ :=
  ((List.range (n - 1)).filter (fun m =>
    (k ^ (m + 1) % n) > (k ^ (m + 2) % n))).length

/-- Smallest $k \in \{1, \dots, n-1\}$ that maximizes `count n k`. -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 0
  else if n = 2 then 1
  else
    let ks := (List.range (n - 1)).map (fun k => k + 1)
    ks.foldl (fun best k => if count n best < count n k then k else best) 1

/-- Conjecture: $a(n) = 2$ if and only if $n = 2^{2^j} + 1$ for some $j \in \mathbb{N}$. -/
@[category research open, AMS 11]
theorem a_is_two_iff_fermat :
    ∀ n : ℕ, n > 2 → a n = 2 → ∃ j : ℕ, n = 2 ^ (2 ^ j) + 1 := by
  sorry

end OeisA089587
