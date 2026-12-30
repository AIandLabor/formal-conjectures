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
# OEIS A034171

OEIS A034171 is the integer sequence starting $1, 6, 42, 315, \dots$ (with offset $0$),
related to the triple factorial numbers A007559$(n + 1)$, satisfying $a_0(0) = 1$ and the
recurrence $(n + 1) a_0(n) = 3(3n + 1) a_0(n - 1)$ for $n \ge 1$.

Working with an offset of $1$, i.e., $b(n) = a_0(n - 1)$ for $n \ge 1$, Peter Bala conjectured
in 2019 that $b(pn) \equiv b(n) \pmod{p^2}$ for every prime $p \equiv 1 \pmod{3}$ and every
positive integer $n$, except those $n$ of the form $n = mp + k$ for $0 \le m \le (p - 1) / 3$
and $1 \le k \le (p - 1) / 3$.

*References:*
- [OEIS A034171](https://oeis.org/A034171).
-/

@[expose] public section

namespace OeisA034171

/-- The $0$-indexed sequence OEIS A034171, defined by $a(0) = 1$ and the recurrence
$(n + 1) a(n) = 3(3n + 1) a(n - 1)$ for $n \ge 1$ (where the division by $n + 1$ is exact). -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => 3 * (3 * (n + 1) + 1) * a n / (n + 2)

/-- Working with an offset of $1$, $a(pn - 1) \equiv a(n - 1) \pmod{p^2}$ for every prime
$p \equiv 1 \pmod{3}$ and all positive integers $n$ except those of the form $n = mp + k$ with
$0 \le m \le (p - 1) / 3$ and $1 \le k \le (p - 1) / 3$. -/
@[category research open, AMS 11]
theorem oeis_A034171 :
    ∀ p n : ℕ, p.Prime → p % 3 = 1 → 1 ≤ n →
      (¬ ∃ m k : ℕ, m ≤ (p - 1) / 3 ∧ 1 ≤ k ∧ k ≤ (p - 1) / 3 ∧ n = m * p + k) →
      a (p * n - 1) ≡ a (n - 1) [MOD p ^ 2] := by
  sorry

/-- Verify the initial offset-$0$ terms $1, 6, 42, 315$ of OEIS A034171. -/
@[category test, AMS 11]
theorem test_initial_values : a 0 = 1 ∧ a 1 = 6 ∧ a 2 = 42 ∧ a 3 = 315 := by
  decide

/-- Verify the congruence for $p = 7$ and the first non-exceptional case $n = 3$. -/
@[category test, AMS 11]
theorem test_p7_n3 : a (7 * 3 - 1) ≡ a (3 - 1) [MOD 7 ^ 2] := by
  change a (7 * 3 - 1) % 7 ^ 2 = a (3 - 1) % 7 ^ 2
  decide

/-- Verify that $n = 1$ (with $m = 0, k = 1$) is indeed an exception for $p = 7$. -/
@[category test, AMS 11]
theorem test_p7_n1_exceptional : ¬ (a (7 * 1 - 1) ≡ a (1 - 1) [MOD 7 ^ 2]) := by
  change a (7 * 1 - 1) % 7 ^ 2 ≠ a (1 - 1) % 7 ^ 2
  decide

end OeisA034171
