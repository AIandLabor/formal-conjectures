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
# OEIS A075855

Let $B_n = \{ (i, j) : 0 \leq i, j < n, (i+j) \equiv 0 \pmod 2 \}$ be the set of "black"
squares on an $n \times n$ chessboard. Two squares are adjacent if their Manhattan
distance is 1. A path is a list of distinct elements of $B_n$ where consecutive
elements are adjacent. $a(n)$ is the maximum length of such a path. For even $n \geq 2$,
it is conjectured that $a(n) = (n^2 - n + 2) / 2$.

*References:*
- [OEIS A075855](https://oeis.org/A075855)
-/

@[expose] public section

namespace OeisA075855

/-- A square `(i, j)` is on the `n × n` board and is black when `i + j` is even. -/
def IsBlack (n i j : ℕ) : Prop :=
  i < n ∧ j < n ∧ (i + j) % 2 = 0

/-- Two squares share an edge. -/
def Adjacent (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

/-- Consecutive squares of a path share an edge. -/
def Chain : List (ℕ × ℕ) → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => Adjacent p q ∧ Chain (q :: rest)

/-- A nonempty path of distinct black squares whose consecutive squares share an edge. -/
def IsValidPath (n : ℕ) (path : List (ℕ × ℕ)) : Prop :=
  path ≠ [] ∧ path.Nodup ∧ (∀ p ∈ path, IsBlack n p.1 p.2) ∧ Chain path

/--
For every even `n ≥ 2`, the longest path on the black squares has length `(n^2 - n + 2) / 2`.
-/
@[category research open, AMS 5]
theorem oeis_a075855_conjecture :
    ∀ n : ℕ, 2 ≤ n ∧ n % 2 = 0 →
      (∃ path : List (ℕ × ℕ), IsValidPath n path ∧ path.length = (n ^ 2 - n + 2) / 2) ∧
      (∀ path : List (ℕ × ℕ), IsValidPath n path → path.length ≤ (n ^ 2 - n + 2) / 2) := by
  sorry

end OeisA075855
