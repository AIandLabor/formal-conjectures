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
# Kourovka Problem 15.104

by P. V. Shumyatsky

Let $n$ be a positive integer and let $w$ be a group word. Suppose that a residually
finite group $G$ satisfies the identity $w^n = 1$. Does it follow that the verbal
subgroup $w(G)$ is locally finite?

This is the restricted Burnside problem when $w = x_1$.

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 15.104.
-/

@[expose] public section

namespace Kourovka.«15.104»

/-- A subgroup is locally finite when each of its finitely generated subgroups is finite. -/
def IsLocallyFiniteSubgroup {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ s : Finset G, (∀ g ∈ s, g ∈ H) → Finite (Subgroup.closure (s : Set G))

/--
**Kourovka 15.104.**

If a residually finite group $G$ satisfies the identity $w^n = 1$ for a positive integer $n$
and a group word $w$, is the verbal subgroup $w(G)$ locally finite?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_104 :
    ∀ (n : ℕ), 0 < n →
      ∀ (w : FreeGroup ℕ) (G : Type) (_ : Group G), Group.ResiduallyFinite G →
        (∀ f : ℕ → G, (FreeGroup.lift f w) ^ n = 1) →
          IsLocallyFiniteSubgroup (Group.verbalSubgroup {w} G) := by
  sorry

/-- The trivial subgroup is locally finite. -/
@[category test, AMS 20]
theorem isLocallyFiniteSubgroup_bot (G : Type) [Group G] :
    IsLocallyFiniteSubgroup (⊥ : Subgroup G) := by
  intro s hs
  have hsub : (s : Set G) ⊆ ({1} : Set G) := by
    intro g hg
    have : g ∈ (⊥ : Subgroup G) := hs g hg
    simpa using this
  have hcl : Subgroup.closure (s : Set G) ≤ Subgroup.closure ({1} : Set G) :=
    Subgroup.closure_mono hsub
  have hbot : Subgroup.closure ({1} : Set G) = ⊥ := by simp
  have : Subgroup.closure (s : Set G) = ⊥ := le_bot_iff.mp (hbot ▸ hcl)
  rw [this]
  infer_instance

/-- Every finite subgroup is locally finite. -/
@[category test, AMS 20]
theorem isLocallyFiniteSubgroup_of_finite {G : Type} [Group G] (H : Subgroup G) [Finite H] :
    IsLocallyFiniteSubgroup H := by
  intro s hs
  have hle : Subgroup.closure (s : Set G) ≤ H := by
    rw [Subgroup.closure_le]
    intro g hg
    exact hs g hg
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

/-- The identity word takes only the value $1$. -/
@[category test, AMS 20]
theorem lift_one_word (G : Type) [Group G] (f : ℕ → G) :
    FreeGroup.lift f (1 : FreeGroup ℕ) = 1 := by
  simp

/-- If every value of $w$ is $1$, the verbal subgroup is trivial. -/
@[category test, AMS 20]
theorem verbalSubgroup_eq_bot_of_law {G : Type} [Group G] (w : FreeGroup ℕ)
    (hw : Group.IsLaw w G) : Group.verbalSubgroup {w} G = ⊥ := by
  apply le_antisymm
  · rw [Group.verbalSubgroup_le_iff]
    intro w' hw'
    simp only [Set.mem_singleton_iff] at hw'
    subst hw'
    intro g hg
    rcases hg with ⟨f, rfl⟩
    simp [hw f]
  · exact bot_le

end Kourovka.«15.104»
