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
# The cube-simplex conjecture

Kalai asked whether, for every `k`, there is a dimension `f(k)` such that every polytope of
dimension at least `f(k)` has a `k`-dimensional face that is combinatorially a simplex or a cube.

The conjecture is known for simple polytopes, by a 2026 result of De Loera, Fang, Guo, Lu and
Zheng. It remains open for general polytopes.

*References:*
* G. Kalai, *Five open problems regarding convex polytopes*, 2008.
* Open Problem Garden, *Cube-simplex conjecture*.
-/

@[expose] public section

namespace CubeSimplexConjecture

abbrev Point (d : ℕ) := Fin d → ℝ

def dot {d : ℕ} (a x : Point d) : ℝ :=
  ∑ i, a i * x i

def IsConvexPolytope (d : ℕ) (P : Set (Point d)) : Prop :=
  (∃ V : Finset (Point d), P = convexHull ℝ (V : Set (Point d))) ∧
    Module.finrank ℝ (vectorSpan ℝ P) = d

def IsSupportingHyperplane {d : ℕ} (P : Set (Point d)) (a : Point d) (b : ℝ) : Prop :=
  a ≠ 0 ∧ (∀ x ∈ P, dot a x ≤ b) ∧ ∃ x ∈ P, dot a x = b

def IsFace {d : ℕ} (P F : Set (Point d)) : Prop :=
  ∃ a b, IsSupportingHyperplane P a b ∧ F = P ∩ {x | dot a x = b}

noncomputable def faceDim {d : ℕ} (F : Set (Point d)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ F)

/-- Faces of `P` contained in `F`, including `F` itself when `F` is a face. -/
def IsFaceOf {d : ℕ} (P F G : Set (Point d)) : Prop :=
  (IsFace P G ∨ G = F) ∧ G ⊆ F

/-- Vertices of a face. -/
def IsVertexOf {d : ℕ} (P F v : Set (Point d)) : Prop :=
  IsFaceOf P F v ∧ faceDim v = 0

/-- A face is a simplex when it has one more vertex than its dimension and every set of its
vertices is the vertex set of a face of the face. -/
def IsSimplexFace (d : ℕ) (P F : Set (Point d)) : Prop :=
  Nat.card {v : Set (Point d) // IsVertexOf P F v} = faceDim F + 1 ∧
    ∀ S : Set {v : Set (Point d) // IsVertexOf P F v}, S.Nonempty →
      ∃ G : Set (Point d), IsFaceOf P F G ∧
        {v : Set (Point d) // IsVertexOf P F v ∧ (v : Set (Point d)) ⊆ G} = S

def stdCube (k : ℕ) : Set (Point k) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

def IsCubeFace (k : ℕ) (C : Set (Point k)) : Prop :=
  ∃ s : Fin k → Option Bool,
    C = {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∀ i, (s i = none) ∨ (s i = some false ∧ x i = 0) ∨ (s i = some true ∧ x i = 1)}

/-- A face is combinatorially a cube when its face poset is isomorphic to that of a cube of
the same dimension. -/
def IsCombinatorialCube (d : ℕ) (P F : Set (Point d)) : Prop :=
  ∃ φ : {G : Set (Point d) // IsFaceOf P F G} ≃
      {C : Set (Point (faceDim F)) // IsCubeFace (faceDim F) C ∨ C = stdCube (faceDim F)},
    ∀ A B, A.1 ⊆ B.1 ↔ (φ A).1 ⊆ (φ B).1

/--
**Cube-simplex conjecture.**

For every `k`, is there a dimension bound such that every polytope of at least that dimension
has a `k`-face that is a simplex or combinatorially a cube?
-/
@[category research open, question, AMS 52]
theorem cube_simplex_conjecture :
    ∀ k : ℕ, ∃ f : ℕ, ∀ d : ℕ, f ≤ d → ∀ P : Set (Point d), IsConvexPolytope d P →
      ∃ F : Set (Point d), IsFace P F ∧ faceDim F = k ∧
        (IsSimplexFace d P F ∨ IsCombinatorialCube d P F) := by
  sorry

/-- The convex hull of a finite set is convex. -/
@[category test, AMS 52]
theorem finite_convexHull_convex {d : ℕ} (V : Finset (Point d)) :
    Convex ℝ (convexHull ℝ (V : Set (Point d))) :=
  convex_convexHull ℝ _

/-- The standard cube is convex. -/
@[category test, AMS 52]
theorem stdCube_convex (k : ℕ) : Convex ℝ (stdCube k) := by
  intro x hx y hy a b ha hb hab i
  constructor
  · have : 0 ≤ a * x i + b * y i := add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1)
    simpa [Pi.add_apply, Pi.smul_apply] using this
  · have hx' : a * x i ≤ a := by simpa using mul_le_mul_of_nonneg_left (hx i).2 ha
    have hy' : b * y i ≤ b := by simpa using mul_le_mul_of_nonneg_left (hy i).2 hb
    have : a * x i + b * y i ≤ 1 := by linarith
    simpa [Pi.add_apply, Pi.smul_apply] using this

/-- The whole standard cube is one of its cube faces, or the cube itself. -/
@[category test, AMS 52]
theorem stdCube_isCubeFace (k : ℕ) : IsCubeFace k (stdCube k) := by
  refine ⟨fun _ => none, ?_⟩
  ext x
  simp [stdCube]

/-- A face is contained in the polytope. -/
@[category test, AMS 52]
theorem face_subset {d : ℕ} {P F : Set (Point d)} (h : IsFace P F) : F ⊆ P := by
  rcases h with ⟨a, b, _, rfl⟩
  exact Set.inter_subset_left

end CubeSimplexConjecture
