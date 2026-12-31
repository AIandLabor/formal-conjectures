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
# Covering a square with unit squares

For any integer $n$, it is impossible to cover a square of side length greater
than $n$ with $n^2+1$ unit squares. The unit squares may be rotated.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/covering_a_square_with_unit_squares).
-/

@[expose] public section

namespace CoveringSquareWithUnitSquares

abbrev Point := ℝ × ℝ

/-- The axis-aligned square $[0, s] \times [0, s]$. -/
def square (s : ℝ) : Set Point := {p | 0 ≤ p.1 ∧ p.1 ≤ s ∧ 0 ≤ p.2 ∧ p.2 ≤ s}

/--
A unit square: the image of $[0,1]^2$ under a rigid motion, allowing rotation.
The motion is `p ↦ c + (cos θ, sin θ)` applied to `p`, possibly reflected.
-/
def IsUnitSquare (S : Set Point) : Prop :=
  ∃ (c : Point) (θ : ℝ) (refl : Bool),
    S = {p | ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      p = (c.1 + u * Real.cos θ - (if refl then -v else v) * Real.sin θ,
           c.2 + u * Real.sin θ + (if refl then -v else v) * Real.cos θ)}

/-- `k` unit squares cover the square of side `s`. -/
def Covers (k : ℕ) (s : ℝ) : Prop :=
  ∃ Q : Fin k → Set Point, (∀ i, IsUnitSquare (Q i)) ∧ square s ⊆ ⋃ i, Q i

/--
**Covering a square with unit squares.**

For every integer $n \ge 1$ and every $s > n$, the square of side $s$ cannot be
covered by $n^2+1$ unit squares.
-/
@[category research open, AMS 52]
theorem covering_square_with_unit_squares :
    ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (n : ℝ) < s → ¬ Covers (n ^ 2 + 1) s := by
  sorry

/-- The unit square itself is a unit square. -/
@[category test, AMS 52]
theorem unit_square_isUnitSquare : IsUnitSquare (square 1) := by
  refine ⟨(0, 0), 0, false, ?_⟩
  ext p
  constructor
  · intro hp
    exact ⟨p.1, p.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, by simp⟩
  · rintro ⟨u, v, hu0, hu1, hv0, hv1, rfl⟩
    simp [square, hu0, hu1, hv0, hv1]

/-- One unit square covers the unit square. -/
@[category test, AMS 52]
theorem covers_one : Covers 1 1 := by
  refine ⟨fun _ => square 1, fun _ => unit_square_isUnitSquare, ?_⟩
  intro p hp
  exact Set.mem_iUnion.2 ⟨0, hp⟩

/-- A square of side zero is a single point, contained in the unit square. -/
@[category test, AMS 52]
theorem zero_square : square 0 = {(0, 0)} := by
  ext p
  constructor
  · intro hp
    have h1 : p.1 = 0 := le_antisymm hp.2.1 hp.1
    have h2 : p.2 = 0 := le_antisymm hp.2.2.2 hp.2.2.1
    exact Prod.ext h1 h2
  · intro hp
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    simp [square]

end CoveringSquareWithUnitSquares
