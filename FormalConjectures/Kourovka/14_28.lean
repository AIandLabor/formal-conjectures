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
# Kourovka Problem 14.28

by A. F. Vasiliev

Let `𝔉` be a soluble Fitting formation of finite groups with Kegel's property, that is,
`𝔉` contains every finite group of the form `G = A B = B C = C A` if `A`, `B`, `C` are in `𝔉`.
Is `𝔉` a saturated formation?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 14.28.
-/

@[expose] public section

open scoped Pointwise

namespace Kourovka.«14.28»

/-- A finite group, bundled with its group structure. -/
structure FiniteGrp where
  carrier : Type
  group : Group carrier
  finite : Finite carrier

attribute [instance] FiniteGrp.group FiniteGrp.finite

/-- Two bundled finite groups are isomorphic. -/
def Iso (G H : FiniteGrp) : Prop :=
  Nonempty (G.carrier ≃* H.carrier)

/-- A class of finite groups, closed under isomorphism. -/
structure GroupClass where
  mem : FiniteGrp → Prop
  iso_closed : ∀ G H, Iso G H → mem G → mem H

/-- The quotient of a finite group by a normal subgroup. -/
def quotient (G : FiniteGrp) (N : Subgroup G.carrier) [N.Normal] : FiniteGrp where
  carrier := G.carrier ⧸ N
  group := inferInstance
  finite := inferInstance

/-- A subgroup of a finite group, bundled. -/
def subgroup (G : FiniteGrp) (H : Subgroup G.carrier) : FiniteGrp where
  carrier := H
  group := inferInstance
  finite := inferInstance

/-- A formation is closed under quotients and under intersections of kernels. -/
def IsFormation (F : GroupClass) : Prop :=
  (∀ (G : FiniteGrp) (N : Subgroup G.carrier) [N.Normal], F.mem G → F.mem (quotient G N)) ∧
  (∀ (G : FiniteGrp) (N M : Subgroup G.carrier) [N.Normal] [M.Normal],
    F.mem (quotient G N) → F.mem (quotient G M) → F.mem (quotient G (N ⊓ M)))

/-- A Fitting class is closed under normal subgroups and under products of normal subgroups. -/
def IsFittingClass (F : GroupClass) : Prop :=
  (∀ (G : FiniteGrp) (N : Subgroup G.carrier) [N.Normal], F.mem G → F.mem (subgroup G N)) ∧
  (∀ (G : FiniteGrp) (A B : Subgroup G.carrier) [A.Normal] [B.Normal],
    F.mem (subgroup G A) → F.mem (subgroup G B) →
      F.mem (subgroup G (A ⊔ B)))

/-- A soluble class contains only soluble groups. -/
def IsSolubleClass (F : GroupClass) : Prop :=
  ∀ G : FiniteGrp, F.mem G → Group.IsSolvable G.carrier

/-- `G` is the product of subgroups `A` and `B`. -/
def IsProduct (G : FiniteGrp) (A B : Subgroup G.carrier) : Prop :=
  (A : Set G.carrier) * (B : Set G.carrier) = Set.univ

/-- Kegel's property: if `G = AB = BC = CA` and `A`, `B`, `C` belong to the class, then so does `G`. -/
def HasKegelProperty (F : GroupClass) : Prop :=
  ∀ (G : FiniteGrp) (A B C : Subgroup G.carrier),
    IsProduct G A B → IsProduct G B C → IsProduct G C A →
    F.mem (subgroup G A) → F.mem (subgroup G B) → F.mem (subgroup G C) →
    F.mem G

/-- A formation is saturated if `G / Φ(G)` in the class implies `G` is in the class. -/
def IsSaturated (F : GroupClass) : Prop :=
  ∀ G : FiniteGrp, F.mem (quotient G (frattini G.carrier)) → F.mem G

/--
**Kourovka 14.28.**

Is every soluble Fitting formation with Kegel's property saturated?
-/
@[category research open, question, AMS 20]
theorem kourovka_14_28 :
    ∀ F : GroupClass, IsSolubleClass F → IsFittingClass F → IsFormation F →
      HasKegelProperty F → IsSaturated F := by
  sorry

/-- Isomorphism of bundled finite groups is reflexive. -/
@[category test, AMS 20]
theorem iso_refl (G : FiniteGrp) : Iso G G :=
  ⟨MulEquiv.refl _⟩

/-- A group is the product of itself and itself. -/
@[category test, AMS 20]
theorem product_top_top (G : FiniteGrp) : IsProduct G ⊤ ⊤ := by
  apply Set.eq_univ_of_forall
  intro x
  exact ⟨x, trivial, 1, trivial, by simp⟩

/-- The trivial subgroup is normal. -/
@[category test, AMS 20]
theorem bot_normal (G : FiniteGrp) : (⊥ : Subgroup G.carrier).Normal :=
  inferInstance

end Kourovka.«14.28»
