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
# Kourovka Problem 15.98

by L. A. Shemetkov

Let `F` be a saturated formation, and `G` a finite soluble minimal
non-`F`-group such that the `F`-residual `G^F` is a Sylow `p`-subgroup of `G`.
Is it true that `G^F` is isomorphic to a factor group of a Sylow `p`-subgroup
of `PSU(3, p^(2n))`?

This is true for the formation of finite nilpotent groups.

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 15.98.
-/

@[expose] public section

open scoped MatrixGroups

namespace Kourovka.«15.98»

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

/-- Quotient using an explicit normality proof. -/
def quotientOf (G : FiniteGrp) (N : Subgroup G.carrier) (hN : N.Normal) : FiniteGrp :=
  @quotient G N hN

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

/-- A formation is saturated if `G / Φ(G)` in the class implies `G` is in the class. -/
def IsSaturated (F : GroupClass) : Prop :=
  ∀ G : FiniteGrp, F.mem (quotient G (frattini G.carrier)) → F.mem G

/-- `G` is a minimal non-`F`-group: it is not in `F`, but every proper subgroup is. -/
def IsMinimalNonF (F : GroupClass) (G : FiniteGrp) : Prop :=
  ¬ F.mem G ∧ ∀ H : Subgroup G.carrier, H ≠ ⊤ → F.mem (subgroup G H)

/-- `N` is the `F`-residual of `G`: the smallest normal subgroup whose quotient lies in `F`. -/
def IsResidual (F : GroupClass) (G : FiniteGrp) (N : Subgroup G.carrier) : Prop :=
  ∃ hN : N.Normal,
    F.mem (quotientOf G N hN) ∧
    ∀ M : Subgroup G.carrier, ∀ hM : M.Normal,
      F.mem (quotientOf G M hM) → N ≤ M

/-- Quotient of a subgroup by a normal subgroup of it. -/
def quotSub {G : Type*} [Group G] (S : Subgroup G) (M : Subgroup S) (hM : M.Normal) : Type _ :=
  letI : M.Normal := hM
  S ⧸ M

/-- `H` is a Sylow `p`-subgroup of `G`. -/

def IsSylowP (p : ℕ) (G : FiniteGrp) (H : Subgroup G.carrier) : Prop :=
  p.Prime ∧ IsPGroup p H ∧ ¬ p ∣ H.index

/-- The projective special unitary group `PSU(3, K)`, as `SU(3, K)` modulo its centre. -/
abbrev PSU3 (K : Type*) [CommRing K] [StarRing K] :=
  Matrix.specialUnitaryGroup (Fin 3) K ⧸
    Subgroup.center (Matrix.specialUnitaryGroup (Fin 3) K)

/-- `K` is a finite field of order `q^2`, and its star is the `q`-power Frobenius. -/
def IsUnitaryField (K : Type*) [Field K] [StarRing K] (q : ℕ) : Prop :=
  Finite K ∧ Nat.card K = q ^ 2 ∧ ∀ x : K, star x = x ^ q

/--
**Kourovka 15.98.**

Let `F` be a saturated formation and `G` a finite soluble minimal non-`F`-group
whose `F`-residual is a Sylow `p`-subgroup. Is that residual isomorphic to a
quotient of a Sylow `p`-subgroup of `PSU(3, p^(2n))` for some `n`?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_98 :
    ∀ F : GroupClass, IsFormation F → IsSaturated F →
      ∀ G : FiniteGrp, Group.IsSolvable G.carrier → IsMinimalNonF F G →
        ∀ (p : ℕ) (R : Subgroup G.carrier), IsResidual F G R → IsSylowP p G R →
          ∃ n : ℕ, 1 ≤ n ∧
            ∃ (K : Type) (_ : Field K) (_ : StarRing K),
              IsUnitaryField K (p ^ n) ∧
              ∃ hfin : Finite (PSU3 K),
              ∃ (S : Subgroup (PSU3 K)) (M : Subgroup S) (hM : M.Normal),
                IsSylowP p { carrier := PSU3 K, group := inferInstance, finite := hfin } S ∧
                ∃ f : S →* R, Function.Surjective f ∧ f.ker = M := by
  sorry

/-- Isomorphism of bundled finite groups is reflexive. -/
@[category test, AMS 20]
theorem iso_refl (G : FiniteGrp) : Iso G G :=
  ⟨MulEquiv.refl _⟩

/-- The trivial subgroup is normal. -/
@[category test, AMS 20]
theorem bot_normal (G : FiniteGrp) : (⊥ : Subgroup G.carrier).Normal :=
  inferInstance

/-- The whole group has index one. -/
@[category test, AMS 20]
theorem index_top (G : FiniteGrp) : (⊤ : Subgroup G.carrier).index = 1 :=
  Subgroup.index_top

end Kourovka.«15.98»
