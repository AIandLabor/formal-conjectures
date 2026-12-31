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
# Problem 17.126

by P. Shumyatsky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 17.126.

Suppose that $G$ is a residually finite group satisfying the identity $[x, y]^n = 1$.
Must $[G, G]$ be locally finite?

The notebook records an equivalent question: if $G$ is a finite soluble group satisfying the
identity $[x, y]^n = 1$, is the Fitting height of $G$ bounded in terms of $n$?

A group is locally finite if every finitely generated subgroup is finite.
-/

@[expose] public section

open scoped commutatorElement

namespace Kourovka.«17.126»

/-- A subgroup is locally finite when each of its finitely generated subgroups is finite. -/
def IsLocallyFiniteSubgroup {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ s : Finset G, (∀ g ∈ s, g ∈ H) → Finite (Subgroup.closure (s : Set G))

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
  have hbot : Subgroup.closure ({1} : Set G) = ⊥ := by
    simp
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

/-- The commutator subgroup of an abelian group is trivial, hence locally finite. -/
@[category test, AMS 20]
theorem commutator_locallyFinite_of_comm {G : Type} [CommGroup G] :
    IsLocallyFiniteSubgroup (commutator G) := by
  have h : commutator G = ⊥ := commutator_eq_bot (G := G)
  rw [h]
  exact isLocallyFiniteSubgroup_bot G

/-- In an abelian group every commutator is $1$, so $[x, y]^n = 1$ for every $n$. -/
@[category test, AMS 20]
theorem commutator_pow_eq_one_of_comm {G : Type} [CommGroup G] (n : ℕ) (x y : G) :
    ⁅x, y⁆ ^ n = 1 := by
  simp [commutatorElement_def]

/--
**Kourovka Problem 17.126 (P. Shumyatsky).**

Suppose that $G$ is a residually finite group satisfying the identity $[x, y]^n = 1$ for some
positive integer $n$. Must the commutator subgroup $[G, G]$ be locally finite?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_126 :
    ∀ (n : ℕ), 0 < n →
      ∀ (G : Type) (_ : Group G), Group.ResiduallyFinite G →
        (∀ x y : G, ⁅x, y⁆ ^ n = 1) →
          IsLocallyFiniteSubgroup (commutator G) := by
  sorry

end Kourovka.«17.126»
