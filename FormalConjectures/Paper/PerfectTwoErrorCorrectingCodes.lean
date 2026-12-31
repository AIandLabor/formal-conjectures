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
# Perfect 2-error-correcting codes over arbitrary finite alphabets

Does there exist a nontrivial perfect 2-error-correcting code over any finite alphabet,
other than the ternary Golay code?

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/perfect_2_error_correcting_codes_over_arbitrary_finite_alphabets)
-/

@[expose] public section

namespace PerfectTwoErrorCorrectingCodes

/-- Hamming distance between words of length `n`. -/
def hammingDist {α : Type*} [DecidableEq α] {n : ℕ} (x y : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

/-- A code is perfect 2-error-correcting if the closed balls of radius 2 around codewords
partition the ambient space. -/
def IsPerfectTwo {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [DecidableEq (Fin n → α)]
    (C : Finset (Fin n → α)) : Prop :=
  (∀ x y, x ∈ C → y ∈ C → x ≠ y → 5 ≤ hammingDist x y) ∧
  ∀ x : Fin n → α, ∃! c, c ∈ C ∧ hammingDist x c ≤ 2

/-- A code is trivial if it has at most one word, or is the whole space with minimum distance large. -/
def IsTrivial {α : Type*} [Fintype α] {n : ℕ} (C : Finset (Fin n → α)) : Prop :=
  C.card ≤ 1 ∨ C = Finset.univ

/--
**Perfect 2-error-correcting codes over arbitrary finite alphabets.**

Does there exist a nontrivial perfect 2-error-correcting code over a finite alphabet
of size at least 2, other than the ternary Golay code?

The ternary Golay code has length 11, alphabet size 3, and 729 codewords.
The question is recorded as a yes/no existence question.
-/
@[category research open, question, AMS 94]
theorem perfect_two_error_correcting_codes :
    ∃ (q n : ℕ) (_ : 2 ≤ q) (C : Finset (Fin n → Fin q)),
      IsPerfectTwo C ∧ ¬ IsTrivial C ∧
        ¬ (q = 3 ∧ n = 11 ∧ C.card = 729) := by
  sorry

/-- The Hamming distance from a word to itself is zero. -/
@[category test, AMS 94]
theorem hammingDist_self {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    hammingDist x x = 0 := by
  simp [hammingDist]

/-- Hamming distance is symmetric. -/
@[category test, AMS 94]
theorem hammingDist_comm {α : Type*} [DecidableEq α] {n : ℕ} (x y : Fin n → α) :
    hammingDist x y = hammingDist y x := by
  simp [hammingDist, ne_comm]

/-- A singleton code has at most one word. -/
@[category test, AMS 94]
theorem singleton_trivial {α : Type*} [Fintype α] {n : ℕ} (c : Fin n → α) :
    IsTrivial ({c} : Finset (Fin n → α)) := by
  exact Or.inl (by simp [Finset.card_singleton])

end PerfectTwoErrorCorrectingCodes
