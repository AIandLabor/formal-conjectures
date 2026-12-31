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
# Kourovka Problem 9.14

Is a group locally finite if it decomposes into a product of periodic abelian subgroups
which commute pairwise?

*References:*
* D. I. Zaitsev, The Kourovka Notebook, Problem 9.14.
-/

@[expose] public section

namespace Kourovka.«9.14»

/-- A group is locally finite when every finitely generated subgroup is finite. -/
def LocallyFinite (G : Type*) [Group G] : Prop :=
  ∀ s : Finset G, Finite (Subgroup.closure (s : Set G))

/-- A subgroup is periodic when every element has finite order. -/
def PeriodicSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ h ∈ H, IsOfFinOrder h

/-- Two subgroups commute when their product sets agree in either order. -/
def CommuteSubgroups {G : Type*} [Group G] (A B : Subgroup G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∃ a' ∈ A, ∃ b' ∈ B, a * b = b' * a'

/-- `G` is the product of the subgroups in the family. -/
def IsProductOf {G : Type*} [Group G] {ι : Type*} (H : ι → Subgroup G) : Prop :=
  ∀ g : G, ∃ l : List ι, ∃ xs : List G,
    xs.length = l.length ∧
    (∀ p ∈ List.zip l xs, p.2 ∈ H p.1) ∧ xs.prod = g

/--
**Kourovka 9.14.**

If a group is a product of pairwise commuting periodic abelian subgroups, must it be
locally finite?
-/
@[category research open, question, AMS 20]
theorem kourovka_9_14 (G : Type) [Group G] {ι : Type*} (H : ι → Subgroup G)
    (hprod : IsProductOf H)
    (hab : ∀ i, ∀ a ∈ H i, ∀ b ∈ H i, a * b = b * a)
    (hper : ∀ i, PeriodicSubgroup (H i))
    (hcomm : ∀ i j, CommuteSubgroups (H i) (H j)) :
    LocallyFinite G := by
  sorry

/-- The identity has finite order. -/
@[category test, AMS 20]
theorem one_finite_order (G : Type*) [Group G] : IsOfFinOrder (1 : G) :=
  IsOfFinOrder.one

/-- The trivial subgroup is periodic. -/
@[category test, AMS 20]
theorem bot_periodic (G : Type*) [Group G] : PeriodicSubgroup (⊥ : Subgroup G) := by
  intro h hh
  simp at hh
  subst hh
  exact IsOfFinOrder.one

/-- The trivial subgroup commutes with every subgroup. -/
@[category test, AMS 20]
theorem bot_commutes {G : Type*} [Group G] (A : Subgroup G) :
    CommuteSubgroups (⊥ : Subgroup G) A := by
  intro a ha b hb
  have ha1 : a = 1 := by simpa using ha
  subst ha1
  exact ⟨1, by simp, b, hb, by simp⟩

/-- A finite group is locally finite. -/
@[category test, AMS 20]
theorem finite_locallyFinite (G : Type*) [Group G] [Finite G] : LocallyFinite G := by
  intro s
  infer_instance

end Kourovka.«9.14»
