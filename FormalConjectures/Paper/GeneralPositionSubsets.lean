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
# General position subsets

What is the least integer $f(n)$ such that every set of at least $f(n)$ points in the
plane contains $n$ collinear points or a subset of $n$ points in general position
(no three collinear)?

The $n \times n$ grid contains no $n+1$ collinear points and no $2n+1$ points in
general position, so $f(n) = \Omega(n^2)$. A counting argument gives
$f(n) = O(n^3)$, and Payne–Wood improved the upper bound to $f(n) = O(n^2 \log n)$.
It is plausible that the grid is extremal and $f(n) = O(n^2)$.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/general_position_subsets), General position subsets.
* M. Payne, D. R. Wood, On the general position subset selection problem, SIAM J. Discrete Math. 27 (2013), 1727–1733.
-/

@[expose] public section

namespace GeneralPositionSubsets

abbrev Point := ℝ × ℝ

/-- $k$ points of $P$ lie on a common line. -/
def HasCollinear (P : Finset Point) (k : ℕ) : Prop :=
  ∃ L : Finset Point, L ⊆ P ∧ L.card = k ∧
    ∃ a b : Point, a ≠ b ∧ ∀ p ∈ L, ∃ t : ℝ, p = (1 - t) • a + t • b

/-- A finite point set is in general position when no three of its points are collinear. -/
def InGeneralPosition (S : Finset Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    ¬ ∃ t : ℝ, c = (1 - t) • a + t • b

/-- $P$ has a subset of $k$ points in general position. -/
def HasGeneralPositionSubset (P : Finset Point) (k : ℕ) : Prop :=
  ∃ S : Finset Point, S ⊆ P ∧ S.card = k ∧ InGeneralPosition S

/-- $m$ is large enough that every planar set of at least $m$ points contains
$n$ collinear points or $n$ points in general position. -/
def Forces (n m : ℕ) : Prop :=
  ∀ P : Finset Point, m ≤ P.card → HasCollinear P n ∨ HasGeneralPositionSubset P n

/--
The least such threshold $f(n)$.

Known bounds: $f(n) = \Omega(n^2)$ from the $n \times n$ grid, and
$f(n) = O(n^2 \log n)$ by Payne–Wood. The determination of $f(n)$ is open.
-/
noncomputable def general_position_subsets.answer (n : ℕ) : ℕ := sorry

/--
**General position subsets.**

$f(n)$ is the least integer such that every set of at least $f(n)$ planar points
contains $n$ collinear points or $n$ points in general position.
-/
@[category research open, question value, AMS 52]
theorem general_position_subsets (n : ℕ) (hn : 3 ≤ n) :
    IsLeast {m : ℕ | Forces n m} (general_position_subsets.answer n) := by
  sorry

/-- A point lies on the line through itself and another point. -/
@[category test, AMS 52]
theorem mem_line_left (a b : Point) : ∃ t : ℝ, a = (1 - t) • a + t • b :=
  ⟨0, by simp⟩

/-- Two distinct points are in general position. -/
@[category test, AMS 52]
theorem two_points_general (a b : Point) :
    InGeneralPosition ({a, b} : Finset Point) := by
  intro x hx y hy z hz hxy hxz hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp_all

/-- The empty set has no three collinear points. -/
@[category test, AMS 52]
theorem empty_general : InGeneralPosition (∅ : Finset Point) := by
  intro a ha
  simp at ha

end GeneralPositionSubsets
