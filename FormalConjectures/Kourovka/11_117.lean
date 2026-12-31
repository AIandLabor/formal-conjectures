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
# Kourovka Problem 11.117

by L. A. Shemetkov

Let `𝔛` be a soluble non-empty Fitting class. Is it true that every finite non-soluble group
possesses an `𝔛`-injector?

A subgroup `V` of `G` is an `𝔛`-injector if, for every subnormal subgroup `S` of `G`,
the intersection `V ∩ S` is `𝔛`-maximal in `S`.

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 11.117.
-/

@[expose] public section

namespace Kourovka.«11.117»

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

/-- A subgroup of a finite group, bundled. -/
def subgroup (G : FiniteGrp) (H : Subgroup G.carrier) : FiniteGrp where
  carrier := H
  group := inferInstance
  finite := inferInstance

/-- A Fitting class is closed under normal subgroups and under products of normal subgroups. -/
def IsFittingClass (F : GroupClass) : Prop :=
  (∀ (G : FiniteGrp) (N : Subgroup G.carrier) [N.Normal], F.mem G → F.mem (subgroup G N)) ∧
  (∀ (G : FiniteGrp) (A B : Subgroup G.carrier) [A.Normal] [B.Normal],
    F.mem (subgroup G A) → F.mem (subgroup G B) →
      F.mem (subgroup G (A ⊔ B)))

/-- A soluble class contains only soluble groups. -/
def IsSolubleClass (F : GroupClass) : Prop :=
  ∀ G : FiniteGrp, F.mem G → Group.IsSolvable G.carrier

/-- `H` is an `F`-maximal subgroup of `S`: it lies in `S`, belongs to `F`, and is maximal with these properties. -/
def IsFMaximalIn (F : GroupClass) (G : FiniteGrp) (S H : Subgroup G.carrier) : Prop :=
  H ≤ S ∧ F.mem (subgroup G H) ∧
    ∀ K : Subgroup G.carrier, H ≤ K → K ≤ S → F.mem (subgroup G K) → K = H

/-- `V` is an `F`-injector of `G` if `V ∩ S` is `F`-maximal in `S` for every subnormal subgroup `S`. -/
def IsInjector (F : GroupClass) (G : FiniteGrp) (V : Subgroup G.carrier) : Prop :=
  ∀ S : Subgroup G.carrier, S.IsSubnormal → IsFMaximalIn F G S (V ⊓ S)

/--
**Kourovka 11.117.**

Does every finite non-soluble group have an injector for every non-empty soluble Fitting class?
-/
@[category research open, question, AMS 20]
theorem kourovka_11_117 :
    ∀ F : GroupClass, IsFittingClass F → IsSolubleClass F →
      (∃ G : FiniteGrp, F.mem G) →
      ∀ G : FiniteGrp, ¬ Group.IsSolvable G.carrier →
        ∃ V : Subgroup G.carrier, IsInjector F G V := by
  sorry

/-- Isomorphism of bundled finite groups is reflexive. -/
@[category test, AMS 20]
theorem iso_refl (G : FiniteGrp) : Iso G G :=
  ⟨MulEquiv.refl _⟩

/-- The whole group is subnormal in itself. -/
@[category test, AMS 20]
theorem top_subnormal (G : FiniteGrp) : (⊤ : Subgroup G.carrier).IsSubnormal :=
  Subgroup.IsSubnormal.top

/-- The trivial subgroup is contained in the whole group. -/
@[category test, AMS 20]
theorem bot_le_top_subgroup (G : FiniteGrp) :
    (⊥ : Subgroup G.carrier) ≤ ⊤ :=
  bot_le

end Kourovka.«11.117»
