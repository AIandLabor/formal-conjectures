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
# OEIS A004123

Number of generalized weak orders on $n$ points. Number of bipartitional
relations on a set of cardinality $n$. Peter Bala conjectures that for any
positive integer $k$, the sequence $a(n) \pmod k$ is eventually periodic
with a period dividing $\phi(k)$.

*References:*
- [OEIS A004123](https://oeis.org/A004123)
-/

@[expose] public section

namespace OeisA004123

/-- The sequence $a(n)$ defined by $\sum_{j=0}^n S(n, j) 2^j j!$, where $S(n, j)$
are Stirling numbers of the second kind. -/
def a (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), Nat.stirlingSecond n j * 2^j * Nat.factorial j

/-- The conjecture states that the sequence $a(n) \pmod k$ is eventually
periodic with period dividing $\phi(k)$. -/
@[category research open, AMS 5]
theorem bala_eventually_periodic :
    ∀ k : ℕ, 1 ≤ k → ∃ N m : ℕ, 1 ≤ m ∧ m ∣ Nat.totient k ∧
      ∀ n : ℕ, N ≤ n → a (n + m) % k = a n % k := by
  sorry

end OeisA004123
