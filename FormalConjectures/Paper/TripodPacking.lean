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
# Tripod packing

How many disjoint tripods can have their apexes packed into an `n × n × n` grid?
Equivalently, how large can a 2-comparable subset of `[n]³` be?

The best known lower bound is `Ω(n^1.546)`, and the best known upper bound is
`n² 2^{O(log* n)}`.

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Tripod_packing), Tripod packing.
-/

@[expose] public section

namespace TripodPacking

abbrev Triple := ℕ × ℕ × ℕ

/-- Two triples are 2-comparable when one is smaller in at least two coordinates,
or larger in at least two coordinates. -/
def TwoComparable (a b : Triple) : Prop :=
  (a.1 < b.1 ∧ a.2.1 < b.2.1) ∨
  (a.1 < b.1 ∧ a.2.2 < b.2.2) ∨
  (a.2.1 < b.2.1 ∧ a.2.2 < b.2.2) ∨
  (b.1 < a.1 ∧ b.2.1 < a.2.1) ∨
  (b.1 < a.1 ∧ b.2.2 < a.2.2) ∨
  (b.2.1 < a.2.1 ∧ b.2.2 < a.2.2)

/-- A point of the `n × n × n` grid, with coordinates in `{1, …, n}`. -/
def InGrid (n : ℕ) (a : Triple) : Prop :=
  1 ≤ a.1 ∧ a.1 ≤ n ∧ 1 ≤ a.2.1 ∧ a.2.1 ≤ n ∧ 1 ≤ a.2.2 ∧ a.2.2 ≤ n

/-- The maximum size of a 2-comparable set of grid points in `[n]³`. -/
noncomputable def maxTripods (n : ℕ) : ℕ :=
  sSup {m | ∃ S : Finset Triple,
    (∀ a ∈ S, InGrid n a) ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → TwoComparable a b) ∧
    S.card = m}

noncomputable def tripod_packing.answer (n : ℕ) : ℕ := sorry

/--
**Tripod packing.**

What is the maximum number of disjoint tripods whose apexes lie in an `n × n × n` grid?
-/
@[category research open, question value, AMS 5]
theorem tripod_packing (n : ℕ) :
    maxTripods n = tripod_packing.answer n := by
  sorry

/-- A triple is not 2-comparable with itself. -/
@[category test, AMS 5]
theorem not_twoComparable_self (a : Triple) : ¬ TwoComparable a a := by
  simp [TwoComparable]

/-- The point `(1,1,1)` lies in every nonempty grid. -/
@[category test, AMS 5]
theorem one_in_grid {n : ℕ} (hn : 1 ≤ n) : InGrid n (1, 1, 1) := by
  simp [InGrid, hn]

/-- 2-comparability is symmetric. -/
@[category test, AMS 5]
theorem twoComparable_symm {a b : Triple} (h : TwoComparable a b) : TwoComparable b a := by
  rcases h with h | h | h | h | h | h <;> simp [TwoComparable] <;> tauto

end TripodPacking
