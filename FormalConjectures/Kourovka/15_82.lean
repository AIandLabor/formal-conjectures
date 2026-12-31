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
# Kourovka Problem 15.82

Suppose that a periodic group $G$ contains a strongly isolated $2$-subgroup $U$.
Is it true that either $G$ is locally finite, or $U$ is a normal subgroup of $G$?

*References:*
* A. I. Sozutov and N. M. Suchkov, The Kourovka Notebook, Problem 15.82.
-/

@[expose] public section

namespace Kourovka.«15.82»

/-- A subgroup `U` is strongly isolated when the centralizer of every non-identity
element of `U` is contained in `U`. -/
def StronglyIsolated {G : Type*} [Group G] (U : Subgroup G) : Prop :=
  ∀ u ∈ U, u ≠ 1 → Subgroup.centralizer ({u} : Set G) ≤ U

/-- A group is locally finite when every finitely generated subgroup is finite. -/
def LocallyFinite (G : Type*) [Group G] : Prop :=
  ∀ s : Finset G, Finite (Subgroup.closure (s : Set G))

/-- A group is periodic when every element has finite order. -/
def Periodic (G : Type*) [Group G] : Prop :=
  ∀ g : G, IsOfFinOrder g

/--
**Kourovka 15.82.**

If a periodic group contains a strongly isolated `2`-subgroup, must the group be
locally finite, or must that subgroup be normal?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_82 (G : Type) [Group G] (hper : Periodic G)
    (U : Subgroup G) (hU : IsPGroup 2 U) (hiso : StronglyIsolated U) :
    LocallyFinite G ∨ U.Normal := by
  sorry

/-- The trivial subgroup is strongly isolated. -/
@[category test, AMS 20]
theorem bot_stronglyIsolated (G : Type*) [Group G] :
    StronglyIsolated (⊥ : Subgroup G) := by
  intro u hu hne
  simp at hu
  exact (hne hu).elim

/-- The identity has finite order. -/
@[category test, AMS 20]
theorem one_finite_order (G : Type*) [Group G] : IsOfFinOrder (1 : G) :=
  IsOfFinOrder.one

/-- The trivial subgroup is a `2`-group. -/
@[category test, AMS 20]
theorem bot_two_group (G : Type*) [Group G] : IsPGroup 2 (⊥ : Subgroup G) :=
  IsPGroup.of_bot

/-- A finite group is periodic. -/
@[category test, AMS 20]
theorem finite_periodic (G : Type*) [Group G] [Finite G] : Periodic G := by
  intro g
  exact isOfFinOrder_of_finite g

end Kourovka.«15.82»
