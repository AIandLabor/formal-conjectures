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
# Fat 4-polytopes

The fatness of a convex 4-polytope $P$ is
$\Phi(P) = (f_1(P) + f_2(P)) / (f_0(P) + f_3(P))$,
where $f_k(P)$ is the number of $k$-dimensional faces of $P$.
Eppstein, Kuperberg and Ziegler asked whether this quantity is bounded:
does there exist a constant $C$ such that every convex 4-polytope has fatness at most $C$?

The question is open for polytopes. In 2025, Hinman constructed arbitrarily fat shellable
3-spheres, which are more general than polytopal spheres, and described this as evidence
that arbitrarily fat polytopes may exist.

*References:*
* G. M. Ziegler, *Face numbers of 4-polytopes and 3-spheres*, Proceedings of the ICM 2002.
  [arXiv:math/0204007](https://arxiv.org/abs/math/0204007)
* D. Eppstein, G. Kuperberg and G. M. Ziegler, *Fat 4-polytopes*, Open Problem Garden.
  [openproblemgarden.org](https://openproblemgarden.org/op/fat_4_polytopes)
* J. Hinman, *Fat Shellable Spheres*, [arXiv:2509.20771](https://arxiv.org/abs/2509.20771).
-/

@[expose] public section

namespace FatFourPolytopes

/-- Euclidean 4-space. -/
abbrev Point := Fin 4 → ℝ

/-- The standard pairing used to write hyperplanes. -/
def dot (a x : Point) : ℝ :=
  ∑ i, a i * x i

/-- A convex 4-polytope is the convex hull of a finite set and has affine dimension 4. -/
def IsConvexPolytope (P : Set Point) : Prop :=
  (∃ V : Finset Point, P = convexHull ℝ (V : Set Point)) ∧
    Module.finrank ℝ (vectorSpan ℝ P) = 4

/-- A supporting hyperplane meets the polytope and leaves it in one closed half-space. -/
def IsSupportingHyperplane (P : Set Point) (a : Point) (b : ℝ) : Prop :=
  a ≠ 0 ∧ (∀ x ∈ P, dot a x ≤ b) ∧ ∃ x ∈ P, dot a x = b

/-- A proper face is the intersection of the polytope with a supporting hyperplane. -/
def IsFace (P F : Set Point) : Prop :=
  ∃ a b, IsSupportingHyperplane P a b ∧ F = P ∩ {x | dot a x = b}

/-- The affine dimension of a set. -/
noncomputable def faceDim (F : Set Point) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ F)

/-- The number of proper faces of dimension `k`. -/
noncomputable def faceCount (P : Set Point) (k : ℕ) : ℕ :=
  Nat.card {F : Set Point // IsFace P F ∧ faceDim F = k}

/-- The fatness `(f₁ + f₂) / (f₀ + f₃)`. -/
noncomputable def fatness (P : Set Point) : ℝ :=
  ((faceCount P 1 + faceCount P 2 : ℕ) : ℝ) / ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ)

/--
**Fat 4-polytopes.**

Does there exist a constant `C` such that every convex 4-polytope has fatness at most `C`?
-/
@[category research open, question, AMS 52]
theorem fat_four_polytopes :
    ∃ C : ℝ, ∀ P : Set Point, IsConvexPolytope P → fatness P ≤ C := by
  sorry

/-- The convex hull of a finite set is convex. -/
@[category test, AMS 52]
theorem finite_convexHull_convex (V : Finset Point) :
    Convex ℝ (convexHull ℝ (V : Set Point)) :=
  convex_convexHull ℝ _

/-- A proper face is contained in the polytope. -/
@[category test, AMS 52]
theorem face_subset {P F : Set Point} (h : IsFace P F) : F ⊆ P := by
  rcases h with ⟨a, b, _, rfl⟩
  exact Set.inter_subset_left

/-- A proper face is nonempty. -/
@[category test, AMS 52]
theorem face_nonempty {P F : Set Point} (h : IsFace P F) : F.Nonempty := by
  rcases h with ⟨a, b, hs, rfl⟩
  rcases hs.2.2 with ⟨x, hx, hxb⟩
  exact ⟨x, hx, hxb⟩

/-- Fatness is nonnegative. -/
@[category test, AMS 52]
theorem fatness_nonneg (P : Set Point) : 0 ≤ fatness P := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end FatFourPolytopes
