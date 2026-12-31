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
# The Dirac–Motzkin conjecture

An ordinary line of a finite planar point set is a line that passes through exactly two of the points.
Dirac conjectured that every set of `n` points, not all collinear, determines at least `⌊n / 2⌋`
ordinary lines. The bound fails for two known configurations, on 7 and on 13 points.

Green and Tao proved the bound for all sufficiently large `n`. The statement for every `n`
outside those two exceptions remains open.

*References:*
* G. Dirac, *Collinearity properties of sets of points*, Quarterly Journal of Mathematics 2 (1951), 221–227.
* B. Green and T. Tao, *On sets defining few ordinary lines*, Discrete Comput. Geom. 50 (2013), 409–468.
-/

@[expose] public section

namespace DiracMotzkin

abbrev Point := EuclideanSpace ℝ (Fin 2)

def orient (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- The line through two distinct points `a` and `b`. -/
def lineThrough (a b : Point) : Set Point :=
  {x | orient a b x = 0}

/-- A line is ordinary when it contains exactly two points of `P`. -/
def IsOrdinaryLine (P : Finset Point) (L : Set Point) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ L = lineThrough a b ∧ (P.filter fun x => orient a b x = 0).card = 2

noncomputable def ordinaryLineCount (P : Finset Point) : ℕ :=
  {L : Set Point | IsOrdinaryLine P L}.ncard

def NotAllCollinear (P : Finset Point) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, orient a b c ≠ 0

/--
**Dirac–Motzkin conjecture.**

Does every finite set of points in the plane, not all collinear and with cardinality other than
7 and 13, determine at least `⌊n / 2⌋` ordinary lines?
-/
@[category research open, question, AMS 52]
theorem dirac_motzkin_conjecture :
    ∀ P : Finset Point, NotAllCollinear P → P.card ≠ 7 → P.card ≠ 13 →
      P.card / 2 ≤ ordinaryLineCount P := by
  sorry

/-- The orientation determinant vanishes on repeated points. -/
@[category test, AMS 52]
theorem orient_self (a b : Point) : orient a b b = 0 := by
  simp [orient]
  ring

/-- The first point lies on the line through itself and another point. -/
@[category test, AMS 52]
theorem left_mem_lineThrough (a b : Point) : a ∈ lineThrough a b := by
  simp [lineThrough, orient]

/-- The second point lies on the line through the first and itself. -/
@[category test, AMS 52]
theorem right_mem_lineThrough (a b : Point) : b ∈ lineThrough a b := by
  simp [lineThrough, orient]
  ring

/-- Three noncollinear points are not all collinear. -/
@[category test, AMS 52]
theorem notAllCollinear_of_orient {P : Finset Point} {a b c : Point}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (h : orient a b c ≠ 0) :
    NotAllCollinear P :=
  ⟨a, ha, b, hb, c, hc, h⟩

end DiracMotzkin
