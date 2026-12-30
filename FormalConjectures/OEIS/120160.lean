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
# OEIS A120160

Let $a(n)$ be a sequence defined by $a(1) = 1$ and $a(n+1) = \lceil (\sum_{i=1}^n a(i))/4 \rceil$.
Let $J(m)$ be the Josephus survivor for $m$ people when every 5th person is removed, with labels
$1, \dots, m$ and counting starting at person 1. The conjecture states that for $m \geq 5$,
$m$ is a term in the sequence $a(n)$ for $n \geq 11$ if and only if $J(m) \in \{1, 2, 3, 4\}$.

*References:*
- [OEIS A120160](https://oeis.org/A120160)
-/

@[expose] public section

namespace OeisA120160

/-- The sequence $a(n)$ defined by $a(1)=1$ and $a(n+1) = \lceil (\sum_{i=1}^n a(i))/4 \rceil$. -/
def aux : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (1, 1)
  | n + 2 =>
    let s := (aux (n + 1)).2
    let v := (s + 3) / 4
    (v, s + v)

/-- The sequence $a(n)$, with $a(0) = 0$ as a dummy value. -/
def a (n : ℕ) : ℕ := (aux n).1

/-- The Josephus survivor $J(m)$ with $k=5$ removals. -/
def J : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => ((J (m + 1) + 4) % (m + 2)) + 1

/-- Conjecture: For $m \geq 5$, $m$ is a term in the sequence $a(n)$ for $n \geq 11$
if and only if $J(m) \in \{1, 2, 3, 4\}$. -/
@[category research open, AMS 11]
theorem oeis_a120160_conjecture (m : ℕ) (hm : m ≥ 5) :
    (∃ n : ℕ, n ≥ 11 ∧ a n = m) ↔ (J m = 1 ∨ J m = 2 ∨ J m = 3 ∨ J m = 4) := by
  sorry

end OeisA120160
