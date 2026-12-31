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
# Kourovka Problem 15.101

A. K. Shlëpkin asked whether a periodic group is locally finite if it has an involution whose
centralizer is locally finite and has a Sylow 2-subgroup of order 2.

*References:*
* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 15.101.
-/

@[expose] public section

namespace Kourovka.«15.101»

def Periodic (G : Type*) [Group G] : Prop :=
  ∀ g : G, IsOfFinOrder g

def LocallyFinite (G : Type*) [Group G] : Prop :=
  ∀ S : Finset G, Finite (Subgroup.closure (S : Set G))

/-- A Sylow 2-subgroup of order 2: a maximal 2-subgroup with exactly two elements. -/
def HasSylowTwoOfOrderTwo (G : Type*) [Group G] : Prop :=
  ∃ P : Subgroup G, Nat.card P = 2 ∧ IsPGroup 2 P ∧
    ∀ Q : Subgroup G, IsPGroup 2 Q → P ≤ Q → Q = P

/--
**Kourovka 15.101.**

If a periodic group has an involution whose centralizer is locally finite and has a Sylow
2-subgroup of order 2, must the group be locally finite?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_101 :
    ∀ (G : Type) [Group G], Periodic G →
      (∃ u : G, u ≠ 1 ∧ u ^ 2 = 1 ∧
        LocallyFinite (Subgroup.centralizer ({u} : Set G)) ∧
        HasSylowTwoOfOrderTwo (Subgroup.centralizer ({u} : Set G))) →
      LocallyFinite G := by
  sorry

/-- The identity has finite order. -/
@[category test, AMS 20]
theorem one_isOfFinOrder (G : Type*) [Group G] : IsOfFinOrder (1 : G) :=
  IsOfFinOrder.one

/-- A finite group is periodic. -/
@[category test, AMS 20]
theorem finite_periodic (G : Type*) [Group G] [Finite G] : Periodic G :=
  fun g => isOfFinOrder_of_finite g

/-- A finite group is locally finite. -/
@[category test, AMS 20]
theorem finite_locallyFinite (G : Type*) [Group G] [Finite G] : LocallyFinite G := by
  intro S
  infer_instance

/-- The centralizer of the identity is the whole group. -/
@[category test, AMS 20]
theorem centralizer_one (G : Type*) [Group G] :
    Subgroup.centralizer ({1} : Set G) = ⊤ := by
  ext g
  simp [Subgroup.mem_centralizer_iff]

end Kourovka.«15.101»
