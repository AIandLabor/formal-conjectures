/-
Copyright 2025 The Formal Conjectures Authors.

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
# OEIS A403724

The Swap Right Sequence (A402410) is defined by starting with the positive integers in order
and at each step $n = 1, 2, 3, \dots$, swapping the integers in positions $n$ and $n + k$,
where $k$ is the integer at position $n + 1$ before the swap. The resulting integer in
position $n$ is $a(n)$.

A403724(n) is the position where the integer $n$ occurs in the Swap Right Sequence A402410,
or $0$ if $n$ does not occur. The conjecture states that every positive integer $n$ eventually
appears in the sequence $a$, which is equivalent to saying that every term of A403724 is nonzero.

*References:*
- [OEIS A403724](https://oeis.org/A403724)
- [OEIS A402410](https://oeis.org/A402410)
-/

@[expose] public section

namespace OeisA403724

/-- The state of the infinite list of integers after $n$ swap steps.
Initially, the state is the identity function `s 0 i = i`.
At each step $n+1$, the values at positions $n+1$ and $(n+1) + k$ are swapped,
where $k$ is the value at position $n+2$ in the current state. -/
def state : ℕ → ℕ → ℕ
  | 0, i => i
  | n + 1, i =>
    let k := state n (n + 2)
    let p1 := n + 1
    let p2 := n + 1 + k
    if i = p1 then state n p2
    else if i = p2 then state n p1
    else state n i

/-- The Swap Right Sequence A402410, where `a n` is the integer at position `n` after step `n`. -/
def a (n : ℕ) : ℕ := state n n

/-- Every positive integer appears in the Swap Right Sequence A402410. -/
@[category research open, AMS 11]
theorem oeis_A403724_nonzero :
    ∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ a n = m := by
  sorry

@[category test, AMS 11]
theorem test_a_values :
    a 1 = 3 ∧ a 2 = 1 ∧ a 3 = 7 ∧ a 4 = 9 := by
  decide

end OeisA403724
