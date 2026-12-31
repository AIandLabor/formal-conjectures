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
# Kourovka Problem 19.59

J. Mycielski asked whether the group of isometries of rational 3-space has a free
non-abelian subgroup in which every non-identity element acts without fixed points.

The corresponding statement is true for real 3-space.

*References:*
* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 19.59.
* G. Tomkowicz and S. Wagon, *The Banach-Tarski Paradox*, Cambridge Univ. Press, 2016.
-/

@[expose] public section

namespace Kourovka.«19.59»

abbrev Q3 := Fin 3 → ℚ

def sqDist (x y : Q3) : ℚ := ∑ i, (x i - y i) ^ 2

/-- A permutation of rational 3-space is an isometry when it preserves squared Euclidean distance. -/
def IsIsometry (f : Equiv.Perm Q3) : Prop :=
  ∀ x y, sqDist (f x) (f y) = sqDist x y

/-- The group of isometries of `Q^3`, as a subgroup of the permutations. -/
def IsometryGroup : Subgroup (Equiv.Perm Q3) where
  carrier := {f | IsIsometry f}
  mul_mem' := by
    intro f g hf hg x y
    change sqDist (f (g x)) (f (g y)) = sqDist x y
    rw [hf, hg]
  one_mem' := by
    intro x y
    rfl
  inv_mem' := by
    intro f hf x y
    have := hf (f⁻¹ x) (f⁻¹ y)
    simpa using this.symm

/-- Every non-identity element of `H` has no fixed point. -/
def FixedPointFree (H : Subgroup (Equiv.Perm Q3)) : Prop :=
  ∀ g ∈ H, g ≠ 1 → ∀ x : Q3, g x ≠ x

/--
**Kourovka 19.59.**

Does the isometry group of rational 3-space have a free non-abelian subgroup whose
non-identity elements have no fixed points?
-/
@[category research open, question, AMS 20 51]
theorem kourovka_19_59 :
    ∃ H : Subgroup (Equiv.Perm Q3), H ≤ IsometryGroup ∧
      (∃ e : H ≃* FreeGroup (Fin 2), True) ∧ FixedPointFree H := by
  sorry

/-- Squared distance is symmetric. -/
@[category test, AMS 20 51]
theorem sqDist_comm (x y : Q3) : sqDist x y = sqDist y x := by
  simp [sqDist]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Squared distance from a point to itself is zero. -/
@[category test, AMS 20 51]
theorem sqDist_self (x : Q3) : sqDist x x = 0 := by
  simp [sqDist]

/-- The identity is an isometry. -/
@[category test, AMS 20 51]
theorem id_isometry : IsIsometry 1 := by
  intro x y
  rfl

/-- The identity has fixed points, so it is excluded from the fixed-point-free condition. -/
@[category test, AMS 20 51]
theorem id_fixes (x : Q3) : (1 : Equiv.Perm Q3) x = x :=
  rfl

end Kourovka.«19.59»
