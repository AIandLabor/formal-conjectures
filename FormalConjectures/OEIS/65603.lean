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
# OEIS A065603

Transposition diameter: the maximal number of block transpositions needed to sort
a permutation of `n` objects, minimized over sorting sequences. Eriksson et al.
conjectured that this diameter equals `⌈(n + 1) / 2⌉` for every `n ≥ 3`, except
for `n = 13` and `n = 15`.

*References:*
- [OEIS A065603](https://oeis.org/A065603)
-/

@[expose] public section

namespace OeisA065603

/--
One block transposition: a contiguous block is cut out and reinserted at another
position. Equivalently, two adjacent blocks are swapped.
-/
def IsBlockTransposition (l m : List ℕ) : Prop :=
  ∃ a b c d : List ℕ, l = a ++ b ++ c ++ d ∧ m = a ++ c ++ b ++ d ∧ b ≠ [] ∧ c ≠ []

/-- `Steps k l m` means `m` is obtained from `l` by exactly `k` block transpositions. -/
inductive Steps : ℕ → List ℕ → List ℕ → Prop
  | refl (l : List ℕ) : Steps 0 l l
  | tail {k : ℕ} {l m m' : List ℕ} :
      Steps k l m → IsBlockTransposition m m' → Steps (k + 1) l m'

/-- The identity permutation of `n` elements, written as the list `[0, 1, ..., n - 1]`. -/
def identity (n : ℕ) : List ℕ := List.range n

/--
The block-transposition distance of a permutation `l`: the least number of block
transpositions taking `l` to the identity.
-/
noncomputable def distance (l : List ℕ) : ℕ :=
  sInf {k : ℕ | Steps k l (identity l.length)}

/-- The permutations of `n` elements, as lists. -/
def permutations (n : ℕ) : Finset (List ℕ) := (identity n).permutations.toFinset

/-- The transposition diameter: the maximum block-transposition distance of a permutation of `n`. -/
noncomputable def diameter (n : ℕ) : ℕ := (permutations n).sup distance

/--
Eriksson's conjecture: for `n ≥ 3`, except `n = 13` and `n = 15`, the transposition
diameter equals `⌈(n + 1) / 2⌉`.
-/
@[category research open, AMS 5]
theorem eriksson_transposition_diameter :
    ∀ n : ℕ, 3 ≤ n → n ≠ 13 → n ≠ 15 → diameter n = (n + 2) / 2 := by
  sorry

end OeisA065603
