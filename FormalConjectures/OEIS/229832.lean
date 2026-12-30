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
# OEIS A229832

A prime $p_i$ is called "weak" (or an "early prime" in Erdős's terminology) if it is less than the
arithmetic mean of the preceding and succeeding primes, i.e., $2 p_i < p_{i-1} + p_{i+1}$.
The sequence A229832 tracks the first term of the smallest sequence of $n$ consecutive weak primes.
It is conjectured that there are arbitrarily long runs of consecutive weak primes.

*References:*
- [OEIS A229832](https://oeis.org/A229832)
- Kuperberg, G., "Numerical counterexamples to the conjecture that all primes are 'early'," 1992.
-/

@[expose] public section

namespace OeisA229832

/--
`p i` denotes the $i$-th prime, where `p 0 = 2`, `p 1 = 3`, etc.
Note: Mathlib's `Nat.nth Nat.Prime i` is 0-indexed.
-/
noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/--
A prime $p_i$ is weak if it is less than the arithmetic mean of its neighbors.
Formally, $2 \cdot p_i < p_{i-1} + p_{i+1}$ for $i \ge 1$.
-/
def IsWeak (i : ℕ) : Prop :=
  1 ≤ i ∧ 2 * p i < p (i - 1) + p (i + 1)

/--
Conjecture: There exist arbitrarily long runs of consecutive weak primes.
That is, for every $n \in \mathbb{N}$, there exists a starting index $i$ such that
all primes $p_{i}, p_{i+1}, \dots, p_{i+n-1}$ are weak.
-/
@[category research open, AMS 11]
theorem arbitrarily_long_runs : ∀ n : ℕ, ∃ i : ℕ, ∀ j : ℕ, j < n → IsWeak (i + j) := by
  sorry

end OeisA229832
