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
# OEIS A394212

The Mian–Chowla sequence is the greedy Sidon sequence. OEIS A394212 lists the positive differences
of its terms, in order of appearance. It is not known whether every positive integer occurs as such
a difference.

*References:*
- [OEIS A394212](https://oeis.org/A394212)
- [OEIS A005282](https://oeis.org/A005282)
-/

@[expose] public section

namespace OeisA394212

/-- A finite set is Sidon if equal pairwise sums come from the same unordered pair. -/
def IsSidonSet (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- The finite initial segment of the Mian–Chowla sequence together with its largest term.
The sequence starts at `1`, and each next term is the smallest larger integer that keeps the
set Sidon. -/
noncomputable def aux : ℕ → Finset ℕ × ℕ
  | 0 => ({1}, 1)
  | n + 1 =>
    let A := (aux n).1
    let s := (aux n).2
    let m := sInf {m : ℕ | s < m ∧ IsSidonSet (insert m A)}
    (insert m A, m)

/-- The Mian–Chowla sequence, indexed from `0`, so that `a 0 = 1`. -/
noncomputable def a (n : ℕ) : ℕ := (aux n).2

/-- It is not known whether every positive integer is a difference of two terms of the Mian–Chowla
sequence. -/
@[category research open, AMS 11]
theorem every_positive_difference :
    ∀ d : ℕ, 0 < d → ∃ i j : ℕ, a i = a j + d := by
  sorry

end OeisA394212
