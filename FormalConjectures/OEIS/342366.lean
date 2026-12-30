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
# OEIS A342366

OEIS A342366 is defined by `a(1) = 1`, `a(2) = 2`, and for `n > 2`, `a(n)` is the least positive
integer not occurring earlier that shares a factor but not a decimal digit with `a(n - 1)`. It is
unknown whether the sequence is a permutation of the positive integers.

*References:*
- [OEIS A342366](https://oeis.org/A342366)
-/

@[expose] public section

namespace OeisA342366

/-- The decimal digits of `n` as a finite set. -/
def digitSet (n : ℕ) : Finset ℕ := (Nat.digits 10 n).toFinset

/-- `m` is a valid successor of `prev` relative to the finite set `used` of earlier terms when `m`
is positive, unused, shares a prime factor with `prev`, and shares no decimal digit with `prev`. -/
def ValidNext (used : Finset ℕ) (prev m : ℕ) : Prop :=
  0 < m ∧ m ∉ used ∧ 1 < Nat.gcd m prev ∧ Disjoint (digitSet m) (digitSet prev)

/-- The successor chosen by the greedy rule, or `0` if no valid successor exists. -/
noncomputable def nextTerm (used : Finset ℕ) (prev : ℕ) : ℕ :=
  open Classical in
  if h : ∃ m, ValidNext used prev m then Nat.find h else 0

/-- The pair `(used terms, latest term)` after the term with index `n`, starting from
`a(1) = 1`, `a(2) = 2`. -/
noncomputable def state : ℕ → Finset ℕ × ℕ
  | 0 => ({1}, 1)
  | 1 => ({1}, 1)
  | 2 => ({1, 2}, 2)
  | n + 3 =>
    let s := state (n + 2)
    let m := nextTerm s.1 s.2
    (insert m s.1, m)

/-- OEIS A342366, indexed from `1`. The value at the unused index `0` is `0`. -/
noncomputable def a (n : ℕ) : ℕ := if n = 0 then 0 else (state n).2

/-- It is unknown whether every positive integer occurs in the sequence. -/
@[category research open, AMS 11]
theorem every_pos_occurs : ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m := by
  sorry

end OeisA342366
