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
# Kourovka Problem 16.98

by A. Turull

Suppose $G$ is a solvable finite group and $A$ is a group of automorphisms of $G$
of relatively prime order. Is there a bound for the Fitting height $h(G)$ of $G$
in terms of $A$ and $h(C_G(A))$, or even in terms of the length $l(A)$ of the
longest chain of nested subgroups of $A$ and $h(C_G(A))$?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 16.98.
-/

@[expose] public section

namespace Kourovka.«16.98»

/-- The Fitting subgroup: the join of all normal nilpotent subgroups. -/
def fitting (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}

/-- Iterated Fitting subgroup. -/
noncomputable def fittingSeries (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊥
  | n + 1 =>
      let N := fittingSeries G n
      haveI : Decidable N.Normal := Classical.propDecidable _
      if h : N.Normal then
        haveI := h
        (fitting (G ⧸ N)).comap (QuotientGroup.mk' N)
      else N

/-- Fitting height. For a finite soluble group the Fitting series reaches the whole group. -/
noncomputable def fittingHeight (G : Type*) [Group G] : ℕ :=
  sInf {k : ℕ | fittingSeries G k = ⊤}

/-- Fixed points of an automorphism group. -/
def fixedSubgroup {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) : Subgroup G where
  carrier := {g | ∀ a : A, φ a g = g}
  mul_mem' := by
    intro x y hx hy a
    simp [hx a, hy a]
  one_mem' := by
    intro a
    simp
  inv_mem' := by
    intro x hx a
    simp [hx a]

/-- The length of the longest strictly ascending chain of subgroups of `A`. -/
noncomputable def subgroupChainLength (A : Type*) [Group A] : ℕ :=
  sSup {n : ℕ | ∃ c : Fin (n + 1) → Subgroup A, StrictMono c}

/--
**Kourovka 16.98, first question.**

Is the Fitting height of a finite soluble group bounded in terms of a coprime
automorphism group `A` and the Fitting height of the fixed-point subgroup?
-/
@[category research open, question, AMS 20]
theorem kourovka_16_98_a :
    ∀ (A : Type) [Group A] [Finite A],
      ∃ bound : ℕ → ℕ,
        ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
          ∀ φ : A →* MulAut G, Function.Injective φ →
            Nat.Coprime (Nat.card A) (Nat.card G) →
              fittingHeight G ≤ bound (fittingHeight (fixedSubgroup φ)) := by
  sorry

/--
**Kourovka 16.98, stronger question.**

Is the Fitting height bounded in terms of the longest subgroup chain of `A`
and the Fitting height of the fixed-point subgroup?
-/
@[category research open, question, AMS 20]
theorem kourovka_16_98_b :
    ∃ bound : ℕ → ℕ → ℕ,
      ∀ (A G : Type) [Group A] [Group G] [Finite A] [Finite G],
        Group.IsSolvable G →
          ∀ φ : A →* MulAut G, Function.Injective φ →
            Nat.Coprime (Nat.card A) (Nat.card G) →
              fittingHeight G ≤
                bound (subgroupChainLength A) (fittingHeight (fixedSubgroup φ)) := by
  sorry

/-- The trivial group has Fitting height zero. -/
@[category test, AMS 20]
theorem fittingSeries_zero (G : Type*) [Group G] : fittingSeries G 0 = ⊥ :=
  rfl

/-- The identity automorphism fixes every element. -/
@[category test, AMS 20]
theorem fixed_one {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) (g : G) :
    φ 1 g = g := by
  simp

/-- The bottom subgroup is contained in the top subgroup. -/
@[category test, AMS 20]
theorem bot_le_top_subgroup (A : Type*) [Group A] : (⊥ : Subgroup A) ≤ ⊤ :=
  bot_le

end Kourovka.«16.98»
