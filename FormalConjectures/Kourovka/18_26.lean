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
# Kourovka Problem 18.26

by V. P. Burichenko

Suppose that a finite group $G$ has a normal series $1 < G_1 < G_2 < G$ such that
$G_1$ and $G_2 / G_1$ are elementary abelian $p$-groups, $G / G_2 \cong A_5 \times A_5$,
and $G_1$ and $G_2 / G_1$ are minimal normal subgroups of $G$ and $G / G_1$
respectively. Is it true that $\operatorname{form}(G)$ has finitely many subformations?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 18.26.
-/

@[expose] public section

namespace Kourovka.«18.26»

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

def InForm (G H : FiniteGrp) : Prop :=
  ∃ n : ℕ, ∃ S : Subgroup (Fin n → G.carrier),
    (∀ i : Fin n, Function.Surjective fun s : S => (s : Fin n → G.carrier) i) ∧
    ∃ N : Subgroup S, ∃ _ : N.Normal, Nonempty (H.carrier ≃* (S ⧸ N))

/-- A subformation of `form(G)` is a formation contained in `form(G)`. -/
def IsSubformationOfForm (G : FiniteGrp) (F : GroupClass) : Prop :=
  IsFormation F ∧ ∀ H : FiniteGrp, F.mem H → InForm G H

/-- Two classes are equal when they contain the same finite groups. -/
def SameClass (F H : GroupClass) : Prop :=
  ∀ K : FiniteGrp, F.mem K ↔ H.mem K

/-- Elementary abelian `p`-group for the given `p`: abelian and every element satisfies `x ^ p = 1`. -/
def IsElementaryAbelianP (p : ℕ) (G : Type*) [Group G] : Prop :=
  (∀ x y : G, x * y = y * x) ∧ ∀ x : G, x ^ p = 1

/-- A nontrivial normal subgroup with no normal subgroup strictly between it and the trivial subgroup. -/
def IsMinimalNormal {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N

/--
**Kourovka 18.26.**

If a finite group has a normal series with the stated elementary abelian and
`A_5 × A_5` factors, where both elementary abelian factors are for the same prime,
does the formation it generates have only finitely many subformations?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_26 :
    ∀ G : FiniteGrp,
      (∃ (p : ℕ) (G1 G2 : Subgroup G.carrier),
        p.Prime ∧
        G1.Normal ∧ G2.Normal ∧ ⊥ < G1 ∧ G1 < G2 ∧ G2 < ⊤ ∧
        IsElementaryAbelianP p G1 ∧
        (∃ h : G1.Normal, haveI := h; IsElementaryAbelianP p (G2 ⧸ G1.subgroupOf G2)) ∧
        (∃ h : G2.Normal, haveI := h;
          Nonempty ((G.carrier ⧸ G2) ≃* (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)))) ∧
        IsMinimalNormal G1 ∧
        (∃ h : G1.Normal, haveI := h;
          ∃ N : Subgroup (G.carrier ⧸ G1),
            IsMinimalNormal N ∧
            N = (G2.map (QuotientGroup.mk' G1)))) →
      Set.Finite {F : GroupClass | IsSubformationOfForm G F} := by
  sorry

/-- Isomorphism of bundled finite groups is reflexive. -/
@[category test, AMS 20]
theorem iso_refl (G : FiniteGrp) : Iso G G :=
  ⟨MulEquiv.refl _⟩

/-- The trivial subgroup is not a minimal normal subgroup. -/
@[category test, AMS 20]
theorem bot_not_minimal_normal (G : Type*) [Group G] :
    ¬ IsMinimalNormal (⊥ : Subgroup G) := by
  intro h
  exact h.2.1 rfl

/-- A group belongs to the formation it generates. -/
@[category test, AMS 20]
theorem inForm_self (G : FiniteGrp) : InForm G G := by
  let S : Subgroup (Fin 1 → G.carrier) := ⊤
  refine ⟨1, S, ?_, ⊥, inferInstance, ?_⟩
  · intro i s
    refine ⟨⟨fun _ => s, trivial⟩, ?_⟩
    rfl
  · let e1 : (S ⧸ (⊥ : Subgroup S)) ≃* S := QuotientGroup.quotientBot
    let e2 : S ≃* (Fin 1 → G.carrier) := Subgroup.topEquiv
    let e3 : (Fin 1 → G.carrier) ≃* G.carrier := MulEquiv.funUnique (Fin 1) G.carrier
    exact ⟨(e1.trans (e2.trans e3)).symm⟩

end Kourovka.«18.26»
