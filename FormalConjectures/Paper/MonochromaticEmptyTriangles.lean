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
# Monochromatic empty triangles

If $X$ is a finite set of points which is 2-coloured, an empty triangle is a set
$T \subseteq X$ with $|T| = 3$ such that the convex hull of $T$ contains no other
point of $X$. It is monochromatic if all points of $T$ have the same colour.

Conjecture: there exists a fixed constant $c > 0$ such that every sufficiently large
2-coloured set of $n$ points in general position has at least $c n^2$ monochromatic
empty triangles. The best published lower bounds are of order $n^{5/4}$ and $n^{4/3}$.

*Reference:* [Open Problem Garden, Monochromatic empty triangles](https://openproblemgarden.org/op/monochromatic_empty_triangles)
-/

@[expose] public section

namespace MonochromaticEmptyTriangles

abbrev Point := EuclideanSpace ℝ (Fin 2)

def orient (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- No three points are collinear. -/
def GeneralPosition (X : Finset Point) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c → orient a b c ≠ 0

/-- `p` lies in the triangle with vertices `a`, `b`, and `c`. -/
def InTriangle (a b c p : Point) : Prop :=
  p ∈ convexHull ℝ ({a, b, c} : Set Point)

/-- The triangle on `a`, `b`, `c` contains no point of `X` other than its vertices. -/
def EmptyTriangle (X : Finset Point) (a b c : Point) : Prop :=
  a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∀ p ∈ X, p ≠ a → p ≠ b → p ≠ c → ¬ InTriangle a b c p

/-- A monochromatic empty triangle, counted as an unordered triple. -/
def IsMonoEmpty (X : Finset Point) (color : Point → Fin 2) (T : Finset Point) : Prop :=
  T ⊆ X ∧ T.card = 3 ∧
    (∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ EmptyTriangle X a b c) ∧
    (∀ a ∈ T, ∀ b ∈ T, color a = color b)

/-- The number of monochromatic empty triangles in a coloured point set. -/
noncomputable def monoEmptyCount (X : Finset Point) (color : Point → Fin 2) : ℕ :=
  haveI : DecidablePred (IsMonoEmpty X color) := Classical.decPred _
  {T ∈ X.powerset | IsMonoEmpty X color T}.card

/--
**Monochromatic empty triangles.**

Is there a constant `c > 0` such that every sufficiently large 2-coloured set of
`n` points in general position determines at least `c n^2` monochromatic empty triangles?
-/
@[category research open, question, AMS 5 52]
theorem monochromatic_empty_triangles :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ X : Finset Point, X.card = n → GeneralPosition X →
        ∀ color : Point → Fin 2,
          c * (n : ℝ) ^ 2 ≤ (monoEmptyCount X color : ℝ) := by
  sorry

/-- The orientation determinant vanishes when two points coincide. -/
@[category test, AMS 52]
theorem orient_self (a b : Point) : orient a b b = 0 := by
  simp [orient]
  ring

/-- Orientation is alternating in the last two arguments. -/
@[category test, AMS 52]
theorem orient_swap (a b c : Point) : orient a b c = - orient a c b := by
  simp [orient]
  ring

/-- A vertex of a triangle lies in its convex hull. -/
@[category test, AMS 52]
theorem vertex_mem_triangle (a b c : Point) : InTriangle a b c a := by
  exact subset_convexHull ℝ _ (by simp)

end MonochromaticEmptyTriangles
