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
# Kourovka Problem 17.119

by E. I. Khukhro

Suppose that a finite soluble group $G$ admits a soluble group of automorphisms $A$
of coprime order such that $C_G(A)$ has rank $r$. Let $|A|$ be the product of $l$
not necessarily distinct primes. Is there a linear function $f$ such that
$G / F_{f(l)}(G)$ has $(|A|, r)$-bounded rank, where $F_{f(l)}(G)$ is the
$f(l)$-th Fitting subgroup?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 17.119.
-/

@[expose] public section

namespace Kourovka.«17.119»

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

/--
**Kourovka 17.119.**

Is there a linear function `f` such that, whenever a finite soluble group `G` admits
a soluble automorphism group `A` of coprime order, the quotient of `G` by the
`f(l)`-th Fitting subgroup has rank bounded in terms of `|A|` and the rank of the
fixed-point subgroup? Here `l` is the number of prime factors of `|A|`, counted
with multiplicity.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_119 :
    ∃ a b : ℕ, ∃ bound : ℕ → ℕ → ℕ,
      ∀ (A G : Type) [Group A] [Group G] [Finite A] [Finite G],
        Group.IsSolvable A → Group.IsSolvable G →
          ∀ φ : A →* MulAut G, Function.Injective φ →
            Nat.Coprime (Nat.card A) (Nat.card G) →
              let l := ArithmeticFunction.cardFactors (Nat.card A)
              let N := fittingSeries G (a * l + b)
              N.Normal ∧
                ∀ hN : N.Normal,
                  haveI := hN
                  Group.rank (G ⧸ N) ≤
                    bound (Nat.card A) (Group.rank (fixedSubgroup φ)) := by
  sorry

/-- The Fitting series starts at the trivial subgroup. -/
@[category test, AMS 20]
theorem fittingSeries_zero (G : Type*) [Group G] : fittingSeries G 0 = ⊥ :=
  rfl

/-- The identity automorphism fixes every element. -/
@[category test, AMS 20]
theorem fixed_one {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) (g : G) :
    φ 1 g = g := by
  simp

/-- The number of prime factors of 1, counted with multiplicity, is zero. -/
@[category test, AMS 20]
theorem cardFactors_one : ArithmeticFunction.cardFactors 1 = 0 := by
  simp

end Kourovka.«17.119»
