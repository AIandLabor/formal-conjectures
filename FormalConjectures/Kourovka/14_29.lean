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
# Kourovka Problem 14.29

by A. F. Vasiliev

Is there a soluble Fitting class of finite groups `𝔉` such that `𝔉` is not a formation and
`A_𝔉 ∩ B_𝔉 ⊆ G_𝔉` for every finite soluble group of the form `G = A B`?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 14.29.
-/

@[expose] public section

open scoped Pointwise

namespace Kourovka.«14.29»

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

/-- `R`, viewed as a subgroup of `G`, is the `F`-radical of the subgroup `A`:
it is contained in `A`, normal in `A`, belongs to `F`, and contains every subgroup of `A`
that is normal in `A` and belongs to `F`. -/
def IsRadicalOf (F : GroupClass) (G : FiniteGrp) (A R : Subgroup G.carrier) : Prop :=
  R ≤ A ∧
  (∀ a ∈ A, ∀ r ∈ R, a * r * a⁻¹ ∈ R) ∧
  F.mem (subgroup G R) ∧
  ∀ N : Subgroup G.carrier, N ≤ A →
    (∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N) →
    F.mem (subgroup G N) → N ≤ R

/--
**Kourovka 14.29.**

Does there exist a soluble Fitting class that is not a formation and whose radicals satisfy
`A_F ∩ B_F ⊆ G_F` whenever a finite soluble group is the product `G = A B`?
-/
@[category research open, question, AMS 20]
theorem kourovka_14_29 :
    ∃ F : GroupClass, IsSolubleClass F ∧ IsFittingClass F ∧ ¬ IsFormation F ∧
      ∀ (G : FiniteGrp) (A B : Subgroup G.carrier),
        Group.IsSolvable G.carrier → IsProduct G A B →
        ∀ RA RB RG : Subgroup G.carrier,
          IsRadicalOf F G A RA →
          IsRadicalOf F G B RB →
          IsRadicalOf F G ⊤ RG →
          RA ⊓ RB ≤ RG := by
  sorry

/-- Isomorphism of bundled finite groups is reflexive. -/
@[category test, AMS 20]
theorem iso_refl (G : FiniteGrp) : Iso G G :=
  ⟨MulEquiv.refl _⟩

/-- The trivial subgroup is normal. -/
@[category test, AMS 20]
theorem bot_normal (G : FiniteGrp) : (⊥ : Subgroup G.carrier).Normal :=
  inferInstance

/-- A group is the product of itself and itself. -/
@[category test, AMS 20]
theorem product_top_top (G : FiniteGrp) : IsProduct G ⊤ ⊤ := by
  apply Set.eq_univ_of_forall
  intro x
  exact ⟨x, trivial, 1, trivial, by simp⟩

end Kourovka.«14.29»
