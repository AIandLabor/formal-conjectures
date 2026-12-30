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
# OEIS A340783

OEIS A340783 is defined by `a(n) = n` for `n ≤ 3`, and for `n > 3`, `a(n)` is the closest number to
`a(n - 1)` that has not occurred earlier and has at least one common factor with `a(n - 2)`, but
none with `a(n - 1)`; in case of a tie, the smaller number is chosen. It is unknown whether all
positive integers eventually appear.

*References:*
- [OEIS A340783](https://oeis.org/A340783)
-/

@[expose] public section

namespace OeisA340783

/-- `m` is a candidate successor when `m` is positive, unused, shares a prime factor with the
term two steps back (`prev2`), and is coprime to the previous term (`prev1`). -/
def Candidate (used : Finset ℕ) (prev2 prev1 m : ℕ) : Prop :=
  0 < m ∧ m ∉ used ∧ 1 < Nat.gcd m prev2 ∧ Nat.gcd m prev1 = 1

/-- The distance between `m` and the previous term. -/
def dist (prev1 m : ℕ) : ℕ := ((m : ℤ) - (prev1 : ℤ)).natAbs

/-- `m` is a valid successor if it is a candidate and no candidate is closer to `prev1`, and no
smaller candidate is equally close. -/
def ValidNext (used : Finset ℕ) (prev2 prev1 m : ℕ) : Prop :=
  Candidate used prev2 prev1 m ∧
    ∀ x, Candidate used prev2 prev1 x →
      dist prev1 m ≤ dist prev1 x ∧ (dist prev1 x = dist prev1 m → m ≤ x)

/-- The successor chosen by the greedy rule, or `0` if no candidate exists. -/
noncomputable def nextTerm (used : Finset ℕ) (prev2 prev1 : ℕ) : ℕ :=
  open Classical in
  if h : ∃ m, ValidNext used prev2 prev1 m then Nat.find h else 0

/-- The triple `(used terms, term two back, latest term)` after the term with index `n`. -/
noncomputable def state : ℕ → Finset ℕ × ℕ × ℕ
  | 0 => ({1}, 0, 1)
  | 1 => ({1}, 0, 1)
  | 2 => ({1, 2}, 1, 2)
  | 3 => ({1, 2, 3}, 2, 3)
  | n + 4 =>
    let s := state (n + 3)
    let m := nextTerm s.1 s.2.1 s.2.2
    (insert m s.1, s.2.2, m)

/-- OEIS A340783, indexed from `1`. The value at the unused index `0` is `0`. -/
noncomputable def a (n : ℕ) : ℕ := if n = 0 then 0 else (state n).2.2

/-- It is unknown whether every positive integer occurs in the sequence. -/
@[category research open, AMS 11]
theorem every_pos_occurs : ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m := by
  sorry

end OeisA340783
