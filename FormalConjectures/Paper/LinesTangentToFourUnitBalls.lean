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
# Lines tangent to four unit balls

What is the maximum number of lines tangent to exactly four of $n$ unit-radius balls in
$\mathbb{R}^3$ and disjoint from the interiors of all the other balls? The maximum is
conjectured to be $\Omega(n^3)$.

*References:*
* [TOPP 61](https://topp.openproblem.net/p61), Lines Tangent to Four Unit Balls.
-/

@[expose] public section


namespace LinesTangentToFourUnitBalls

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The line through `p` with direction `v`. -/
def Line (p v : Space) : Set Space :=
  {x | ∃ t : ℝ, x = p + t • v}

/-- The distance from a point to a line, as the infimum of distances to points of the line. -/
noncomputable def lineDist (c p v : Space) : ℝ :=
  Metric.infDist c (Line p v)

/-- A line is tangent to the unit ball centred at `c` when its distance to `c` is 1. -/
def TangentTo (c p v : Space) : Prop :=
  lineDist c p v = 1

/-- A line misses the interior of the unit ball centred at `c` when its distance to `c` is at least 1. -/
def MissesInterior (c p v : Space) : Prop :=
  1 ≤ lineDist c p v

/-- The centres of the balls touched by the line through `p` with direction `v`. -/
noncomputable def touched (C : Finset Space) (p v : Space) : Finset Space :=
  @Finset.filter _ (fun c => TangentTo c p v) (fun _ => Classical.propDecidable _) C

/-- General position: no line is tangent to five balls, and each quadruple has finitely many
common tangent lines, counted up to the line itself. -/
def GeneralPosition (C : Finset Space) : Prop :=
  (∀ p v : Space, v ≠ 0 → (touched C p v).card ≤ 4) ∧
    ∀ Q : Finset Space, Q ⊆ C → Q.card = 4 →
      {L : Set Space | ∃ p v : Space, v ≠ 0 ∧ L = Line p v ∧ ∀ c ∈ Q, TangentTo c p v}.Finite

/-- A line is counted when it is tangent to exactly four balls and misses the interiors of the others. -/
def IsCountedLine (C : Finset Space) (L : Set Space) : Prop :=
  ∃ p v : Space, v ≠ 0 ∧ L = Line p v ∧
    (touched C p v).card = 4 ∧
    ∀ c ∈ C, MissesInterior c p v

/-- The set of counted lines determined by the centres. -/
def countedLines (C : Finset Space) : Set (Set Space) :=
  {L | IsCountedLine C L}

/-- The maximum number of counted lines over configurations of `n` unit balls in general position. -/
def MaxCounted (n : ℕ) (m : ℕ) : Prop :=
  (∃ C : Finset Space, C.card = n ∧ GeneralPosition C ∧ (countedLines C).ncard = m) ∧
    ∀ C : Finset Space, C.card = n → GeneralPosition C → (countedLines C).ncard ≤ m

/-- The left endpoint of a line lies on the line. -/
@[category test, AMS 52]
theorem mem_line_self (p v : Space) : p ∈ Line p v :=
  ⟨0, by simp⟩

/-- A point one step along the direction lies on the line. -/
@[category test, AMS 52]
theorem mem_line_step (p v : Space) : p + v ∈ Line p v :=
  ⟨1, by simp⟩

/-- The empty configuration touches no balls. -/
@[category test, AMS 52]
theorem touched_empty (p v : Space) : touched ∅ p v = ∅ := by
  simp [touched]

/-- A counted line is a line. -/
@[category test, AMS 52]
theorem counted_is_line {C : Finset Space} {L : Set Space} (h : IsCountedLine C L) :
    ∃ p v : Space, v ≠ 0 ∧ L = Line p v := by
  rcases h with ⟨p, v, hv, hL, -, -⟩
  exact ⟨p, v, hv, hL⟩

/--
**Lines tangent to four unit balls.**

Is the maximum number of lines tangent to exactly four of $n$ unit balls in $\mathbb{R}^3$,
and missing the interiors of the others, $\Omega(n^3)$?
-/
@[category research open, question, AMS 52]
theorem lines_tangent_to_four_unit_balls :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, MaxCounted n m ∧ c * (n : ℝ) ^ 3 ≤ m := by
  sorry

end LinesTangentToFourUnitBalls
