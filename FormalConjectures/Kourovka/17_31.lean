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
# Kourovka Problem 17.31

A group is right-orderable when it admits a total order invariant under right multiplication.

V. V. Bludov and A. H. Rhemtulla asked whether a soluble right-orderable group can have
finite quotient by its derived subgroup.

*References:*
* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 17.31.
-/

@[expose] public section

namespace Kourovka.«17.31»

/-- A right order is a linear order invariant under right multiplication. -/
def IsRightOrder {G : Type*} [Group G] (le : G → G → Prop) : Prop :=
  (∀ a, le a a) ∧
  (∀ a b c, le a b → le b c → le a c) ∧
  (∀ a b, le a b → le b a → a = b) ∧
  (∀ a b, le a b ∨ le b a) ∧
  (∀ a b c, le a b → le (a * c) (b * c))

def IsRightOrderable (G : Type*) [Group G] : Prop :=
  ∃ le : G → G → Prop, IsRightOrder le

/--
**Kourovka 17.31.**

Can a soluble right-orderable group have finite abelianization?
-/
@[category research open, question, AMS 6 20]
theorem kourovka_17_31 :
    ∃ (G : Type) (_ : Group G), Group.IsSolvable G ∧ IsRightOrderable G ∧
      Finite (G ⧸ commutator G) ∧ Nontrivial G := by
  sorry

/-- The usual order on the integers is a right order. -/
@[category test, AMS 6 20]
theorem int_rightOrder : IsRightOrder (fun a b : Multiplicative ℤ => a ≤ b) := by
  refine ⟨fun a => le_rfl, fun a b c hab hbc => le_trans hab hbc, ?_, fun a b => le_total a b, ?_⟩
  · intro a b hab hba
    exact le_antisymm hab hba
  · intro a b c hab
    exact mul_le_mul_left hab c

/-- The integers are right-orderable. -/
@[category test, AMS 6 20]
theorem int_rightOrderable : IsRightOrderable (Multiplicative ℤ) :=
  ⟨_, int_rightOrder⟩

/-- The integers are soluble. -/
@[category test, AMS 6 20]
theorem int_solvable : Group.IsSolvable (Multiplicative ℤ) := by
  infer_instance

/-- The commutator subgroup of an abelian group is trivial. -/
@[category test, AMS 6 20]
theorem int_commutator : commutator (Multiplicative ℤ) = ⊥ :=
  (commutator_eq_bot_iff _).mpr inferInstance

end Kourovka.«17.31»
