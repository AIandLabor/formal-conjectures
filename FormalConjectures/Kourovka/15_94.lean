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
# Kourovka Problem 15.94

by J. Howie

The weight of a group $G$ is the minimum number of generators of $G$ as a normal
subgroup of itself. Let $G = G_1 * \cdots * G_n$ be a free product of $n$ nontrivial
groups. Is the weight of $G$ at least $n/2$?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 15.94.
-/

@[expose] public section

namespace Kourovka.«15.94»

/-- A finite set normally generates `G` when its normal closure is the whole group. -/
def NormallyGenerates {G : Type*} [Group G] (S : Finset G) : Prop :=
  Subgroup.normalClosure (S : Set G) = ⊤

/-- The weight of `G`: the least size of a finite set that normally generates `G`. -/
noncomputable def weight (G : Type*) [Group G] : ℕ :=
  sInf {m : ℕ | ∃ S : Finset G, S.card = m ∧ NormallyGenerates S}

/--
**Kourovka 15.94(a).**

If $G$ is the free product of $n$ nontrivial groups, is the weight of $G$ at least $n/2$?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_94_a :
    ∀ (n : ℕ) (G : Fin n → Type) (_ : ∀ i, Group (G i)),
      (∀ i, Nontrivial (G i)) →
        ∀ S : Finset (Monoid.CoprodI G), NormallyGenerates S → n ≤ 2 * S.card := by
  sorry

/--
**Kourovka 15.94(b).**

The same lower bound if every factor is cyclic.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_94_b :
    ∀ (n : ℕ) (G : Fin n → Type) (_ : ∀ i, Group (G i)),
      (∀ i, Nontrivial (G i)) → (∀ i, IsCyclic (G i)) →
        ∀ S : Finset (Monoid.CoprodI G), NormallyGenerates S → n ≤ 2 * S.card := by
  sorry

/--
**Kourovka 15.94(c).**

The same lower bound for a free product of three nontrivial groups.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_94_c :
    ∀ (G : Fin 3 → Type) (_ : ∀ i, Group (G i)),
      (∀ i, Nontrivial (G i)) →
        ∀ S : Finset (Monoid.CoprodI G), NormallyGenerates S → 3 ≤ 2 * S.card := by
  sorry

/-- The empty set normally generates the trivial group. -/
@[category test, AMS 20]
theorem empty_normallyGenerates_of_subsingleton {G : Type*} [Group G] [Subsingleton G] :
    NormallyGenerates (∅ : Finset G) := by
  apply le_antisymm le_top
  intro g _
  have : g = 1 := Subsingleton.elim _ _
  simp [this]

/-- A singleton consisting of a generator normally generates a cyclic group. -/
@[category test, AMS 20]
theorem singleton_normallyGenerates_of_generator {G : Type*} [Group G] {g : G}
    (hg : Subgroup.closure ({g} : Set G) = ⊤) :
    NormallyGenerates ({g} : Finset G) := by
  apply le_antisymm le_top
  have hle : Subgroup.closure ({g} : Set G) ≤ Subgroup.normalClosure ({g} : Set G) :=
    Subgroup.closure_le_normalClosure
  simpa [hg] using hle

/-- The normal closure of the empty set is trivial. -/
@[category test, AMS 20]
theorem normalClosure_empty (G : Type*) [Group G] :
    Subgroup.normalClosure (∅ : Set G) = ⊥ := by
  simp

end Kourovka.«15.94»
