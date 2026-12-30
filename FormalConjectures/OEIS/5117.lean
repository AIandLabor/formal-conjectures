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
# OEIS A005117

Squarefree numbers: numbers that are not divisible by a square greater than 1.

Zhi-Wei Sun conjectured that for each $n = 2, 3, \ldots$, there are infinitely many
integers $b > a(n)$ such that $\sum_{k=1}^n a(k) b^{k-1}$ is prime, and the smallest
such integer $b$ does not exceed $(n + 3)(n + 4)$, where $a(n)$ is the $n$-th
squarefree positive integer.

*References:*
- [OEIS A005117](https://oeis.org/A005117).
-/

@[expose] public section

namespace OeisA005117

/-- The $n$-th squarefree positive integer, with $a(1) = 1$. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth Squarefree (n - 1)

/-- Zhi-Wei Sun's conjecture on OEIS A005117: for each $n \geq 2$, there are infinitely many
integers $b > a(n)$ such that $\sum_{k=1}^n a(k) b^{k-1}$ is prime, and the smallest such
integer $b$ does not exceed $(n + 3)(n + 4)$. -/
@[category research open, AMS 11]
theorem oeis_A005117 (n : ℕ) (hn : 2 ≤ n) :
    {b : ℕ | a n < b ∧ Nat.Prime (∑ k ∈ Finset.Icc 1 n, a k * b ^ (k - 1))}.Infinite ∧
    ∃ b : ℕ, a n < b ∧ b ≤ (n + 3) * (n + 4) ∧
      Nat.Prime (∑ k ∈ Finset.Icc 1 n, a k * b ^ (k - 1)) := by
  sorry

end OeisA005117
