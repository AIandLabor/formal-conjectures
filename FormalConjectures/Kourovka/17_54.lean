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
# Kourovka Problem 17.54

Does there exist a non-hereditary local formation `F` of finite groups such that,
in every finite group, the `F`-subnormal subgroups form a sublattice of the subgroup lattice?

*References:*
* S. F. Kamornikov, The Kourovka Notebook, Problem 17.54.
-/

@[expose] public section

namespace Kourovka.«17.54»

structure FiniteGrp where
  carrier : Type
  group : Group carrier
  finite : Finite carrier

attribute [instance] FiniteGrp.group FiniteGrp.finite

def Iso (G H : FiniteGrp) : Prop :=
  Nonempty (G.carrier ≃* H.carrier)

structure GroupClass where
  mem : FiniteGrp → Prop
  iso_closed : ∀ G H, Iso G H → mem G → mem H

def quotient (G : FiniteGrp) (N : Subgroup G.carrier) [N.Normal] : FiniteGrp where
  carrier := G.carrier ⧸ N
  group := inferInstance
  finite := inferInstance

def IsFormation (F : GroupClass) : Prop :=
  (∀ (G : FiniteGrp) (N : Subgroup G.carrier) [N.Normal], F.mem G → F.mem (quotient G N)) ∧
  (∀ (G : FiniteGrp) (N M : Subgroup G.carrier) [N.Normal] [M.Normal],
    F.mem (quotient G N) → F.mem (quotient G M) → F.mem (quotient G (N ⊓ M)))

/-- A formation is hereditary when it is closed under subgroups. -/
def IsHereditary (F : GroupClass) : Prop :=
  ∀ (G : FiniteGrp) (H : Subgroup G.carrier),
    F.mem G → F.mem { carrier := H, group := inferInstance, finite := inferInstance }

/-- The subgroup of `G` inducing the identity on a chief factor is encoded by the
centralizer of the quotient action. This is the preimage of the centralizer of the image of `H` in `G / K`, when `K` is normal. -/
def chiefCentralizer {G : Type} [Group G] (H K : Subgroup G) : Subgroup G :=
  let N := Subgroup.normalClosure (K : Set G)
  (Subgroup.centralizer
      ((H.map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N))).comap
    (QuotientGroup.mk' N)

/-- A local formation: there is a formation-valued function on primes such that `G` lies
in the formation exactly when, for every chief factor, the quotient by its centralizer
lies in the formation attached to each prime dividing the chief factor order. -/
def IsLocalFormation (F : GroupClass) : Prop :=
  IsFormation F ∧
    ∃ f : ℕ → GroupClass,
      (∀ p, IsFormation (f p)) ∧
      ∀ G : FiniteGrp,
        F.mem G ↔
          ∀ (H K : Subgroup G.carrier) [H.Normal] [K.Normal],
            K ≤ H →
            (∀ N : Subgroup G.carrier, N.Normal → K ≤ N → N ≤ H → N = K ∨ N = H) →
            H ≠ K →
            ∀ p : ℕ, p.Prime → p ∣ Nat.card (H ⧸ K.subgroupOf H) →
              (f p).mem { carrier := G.carrier ⧸ (chiefCentralizer H K).normalCore, group := inferInstance, finite := inferInstance } 

/-- Core of a subgroup. -/
def core {G : Type} [Group G] (M : Subgroup G) : Subgroup G :=
  M.normalCore

/-- `M` is an `F`-normal maximal subgroup of `G`. -/
def IsFNormalMaximal (F : GroupClass) {G : Type} [Group G] [Finite G] (M : Subgroup G) : Prop :=
  IsCoatom M ∧
    F.mem { carrier := G ⧸ M.normalCore, group := inferInstance, finite := inferInstance }

/-- `H` is `F`-subnormal in `G`. -/
def IsFSubnormal (F : GroupClass) {G : Type} [Group G] [Finite G] (H : Subgroup G) : Prop :=
  H = ⊤ ∨
    ∃ chain : ℕ → Subgroup G, ∃ n : ℕ,
      chain 0 = H ∧ chain n = ⊤ ∧
      ∀ i < n, chain i ≤ chain (i + 1) ∧
        IsFNormalMaximal F (G := chain (i + 1)) ((chain i).subgroupOf (chain (i + 1)))

/-- The `F`-subnormal subgroups form a sublattice: closed under intersection and join. -/
def FSubnormalSublattice (F : GroupClass) : Prop :=
  ∀ (G : FiniteGrp) (H K : Subgroup G.carrier),
    IsFSubnormal F H → IsFSubnormal F K →
      IsFSubnormal F (H ⊓ K) ∧ IsFSubnormal F (H ⊔ K)

/--
**Kourovka 17.54.**

Does there exist a non-hereditary local formation whose subnormal subgroups form a
sublattice in every finite group?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_54 :
    ∃ F : GroupClass,
      IsLocalFormation F ∧ ¬ IsHereditary F ∧ FSubnormalSublattice F := by
  sorry

@[category test, AMS 20]
theorem iso_refl (G : FiniteGrp) : Iso G G :=
  ⟨MulEquiv.refl _⟩

@[category test, AMS 20]
theorem top_fsubnormal (F : GroupClass) (G : Type) [Group G] [Finite G] :
    IsFSubnormal F (⊤ : Subgroup G) :=
  Or.inl rfl

@[category test, AMS 20]
theorem iso_symm {G H : FiniteGrp} (h : Iso G H) : Iso H G := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩

end Kourovka.«17.54»
