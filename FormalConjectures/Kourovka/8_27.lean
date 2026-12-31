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
# Kourovka Problem 8.27

Does the lattice of all varieties of groups possess non-trivial automorphisms?

*References:*
* A. V. Kuznetsov, The Kourovka Notebook, Problem 8.27.
-/

@[expose] public section

namespace Kourovka.«8.27»

abbrev Identity := FreeGroup ℕ

/-- A group satisfies an identity when every evaluation of the word is trivial. -/
def SatisfiesIdentity (G : Type*) [Group G] (w : Identity) : Prop :=
  ∀ f : ℕ → G, FreeGroup.lift f w = 1

/-- A variety, represented by its equationally closed set of identities. -/
def IsVariety (V : Set Identity) : Prop :=
  ∀ w : Identity,
    (∀ (G : Type) [Group G], (∀ v ∈ V, SatisfiesIdentity G v) → SatisfiesIdentity G w) →
      w ∈ V

/-- Variety inclusion: `V` is contained in `W` when `W` satisfies at least the identities of `V`. -/
def VarietyLE (V W : Set Identity) : Prop := W ⊆ V

/-- An order automorphism of the lattice of varieties. -/
structure VarietyAutomorphism where
  toFun : Set Identity → Set Identity
  maps_variety : ∀ V, IsVariety V → IsVariety (toFun V)
  invFun : Set Identity → Set Identity
  left_inv : ∀ V, IsVariety V → invFun (toFun V) = V
  right_inv : ∀ V, IsVariety V → toFun (invFun V) = V
  inv_maps_variety : ∀ V, IsVariety V → IsVariety (invFun V)
  order_preserving : ∀ V W, IsVariety V → IsVariety W →
    (VarietyLE V W ↔ VarietyLE (toFun V) (toFun W))

/--
**Kourovka 8.27.**

Does the lattice of all varieties of groups possess a non-trivial automorphism?
-/
@[category research open, question, AMS 8 20]
theorem kourovka_8_27 :
    ∃ φ : VarietyAutomorphism, ∃ V, IsVariety V ∧ φ.toFun V ≠ V := by
  sorry

/-- The set of all identities is equationally closed. -/
@[category test, AMS 20]
theorem univ_variety : IsVariety (Set.univ : Set Identity) := by
  intro w _
  exact Set.mem_univ w

/-- Every group satisfies the identity `1`. -/
@[category test, AMS 20]
theorem satisfies_one (G : Type*) [Group G] : SatisfiesIdentity G 1 := by
  intro f
  simp

/-- Variety inclusion is reflexive. -/
@[category test, AMS 8]
theorem varietyLE_refl (V : Set Identity) : VarietyLE V V :=
  Set.Subset.rfl

/-- The identity map is an automorphism of the lattice of varieties. -/
@[category test, AMS 8]
def identityAutomorphism : VarietyAutomorphism where
  toFun := id
  maps_variety := fun _ h => h
  invFun := id
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  inv_maps_variety := fun _ h => h
  order_preserving := fun _ _ _ _ => Iff.rfl

/-- The identity automorphism fixes every variety. -/
@[category test, AMS 8]
theorem identityAutomorphism_fixes (V : Set Identity) : identityAutomorphism.toFun V = V := rfl

end Kourovka.«8.27»
