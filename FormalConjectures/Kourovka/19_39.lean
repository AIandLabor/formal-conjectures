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
# Kourovka Problem 19.39

by S. F. Kamornikov

A group is `𝔛`-critical if it does not belong to `𝔛` but all its proper subgroups belong to `𝔛`.
Let `𝔉` be a soluble hereditary formation of finite groups for which all `𝔉`-critical groups
are either groups of prime order or `𝔘`-critical groups, where `𝔘` is the formation of all
supersoluble finite groups. Must `𝔉` be a saturated formation?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 19.39.
-/

@[expose] public section

namespace Kourovka.«19.39»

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

/-- A formation is closed under quotients and under subdirect products,
expressed by intersections of kernels. -/
def IsFormation (F : GroupClass) : Prop :=
  (∀ (G : FiniteGrp) (N : Subgroup G.carrier) [N.Normal], F.mem G → F.mem (quotient G N)) ∧
  (∀ (G : FiniteGrp) (N M : Subgroup G.carrier) [N.Normal] [M.Normal],
    F.mem (quotient G N) → F.mem (quotient G M) → F.mem (quotient G (N ⊓ M)))

/-- A hereditary class is closed under subgroups. -/
def IsHereditary (F : GroupClass) : Prop :=
  ∀ (G : FiniteGrp) (H : Subgroup G.carrier), F.mem G → F.mem (subgroup G H)

/-- A soluble class contains only soluble groups. -/
def IsSolubleClass (F : GroupClass) : Prop :=
  ∀ G : FiniteGrp, F.mem G → Group.IsSolvable G.carrier

/-- `G` is `F`-critical if it is not in `F`, but every proper subgroup is in `F`. -/
def IsCritical (F : GroupClass) (G : FiniteGrp) : Prop :=
  ¬ F.mem G ∧ ∀ H : Subgroup G.carrier, H ≠ ⊤ → F.mem (subgroup G H)

/-- A finite group has prime order. -/
def HasPrimeOrder (G : FiniteGrp) : Prop :=
  (Nat.card G.carrier).Prime

/-- A finite group is supersoluble if it has a normal series with cyclic factors.
The series is a finite chain of normal subgroups of `G`. -/
def IsSupersoluble (G : FiniteGrp) : Prop :=
  ∃ n : ℕ, ∃ s : Fin (n + 1) → Subgroup G.carrier,
    s 0 = ⊥ ∧ s (Fin.last n) = ⊤ ∧
    (∀ i, (s i).Normal) ∧
    (∀ i : Fin n, s i.castSucc ≤ s i.succ) ∧
    (∀ i : Fin n, ∃ _ : ((s i.castSucc).subgroupOf (s i.succ)).Normal,
      IsCyclic (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)))

/-- `G` is critical for supersolubility: it is not supersoluble, but every proper subgroup is. -/
def IsSupersolubleCritical (G : FiniteGrp) : Prop :=
  ¬ IsSupersoluble G ∧ ∀ H : Subgroup G.carrier, H ≠ ⊤ → IsSupersoluble (subgroup G H)

/-- A formation is saturated if `G / Φ(G)` in the class implies `G` is in the class. -/
def IsSaturated (F : GroupClass) : Prop :=
  ∀ G : FiniteGrp, F.mem (quotient G (frattini G.carrier)) → F.mem G

/--
**Kourovka 19.39.**

Must a soluble hereditary formation whose critical groups are either of prime order
or critical for the class of supersoluble groups be saturated?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_39 :
    ∀ F : GroupClass, IsFormation F → IsHereditary F → IsSolubleClass F →
      (∀ G : FiniteGrp, IsCritical F G → HasPrimeOrder G ∨ IsSupersolubleCritical G) →
      IsSaturated F := by
  sorry

/-- Isomorphism of bundled finite groups is reflexive. -/
@[category test, AMS 20]
theorem iso_refl (G : FiniteGrp) : Iso G G :=
  ⟨MulEquiv.refl _⟩

/-- The trivial subgroup is contained in the whole group. -/
@[category test, AMS 20]
theorem bot_le_top_subgroup (G : FiniteGrp) :
    (⊥ : Subgroup G.carrier) ≤ ⊤ :=
  bot_le

/-- A prime order is at least 2. -/
@[category test, AMS 20]
theorem prime_order_two_le (G : FiniteGrp) (h : HasPrimeOrder G) : 2 ≤ Nat.card G.carrier :=
  h.two_le

end Kourovka.«19.39»
