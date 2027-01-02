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
# Kourovka Problem 17.127

Suppose a finite soluble group `G` of derived length `d` admits an elementary abelian
`p`-group of automorphisms `A` of order `p^n` with `C_G(A) = 1`. Must `G` have a normal
series of `n`-bounded length whose factors are nilpotent of `(p, n, d)`-bounded class?

*References:*
* P. Shumyatsky, The Kourovka Notebook, Problem 17.127.
-/

@[expose] public section

namespace Kourovka.«17.127»

/-- `A` acts fixed-point-freely on `G`: only the identity is fixed by every automorphism in `A`. -/
def FixedPointFree {G : Type*} [Group G] (A : Subgroup (MulAut G)) : Prop :=
  ∀ g : G, (∀ a ∈ A, a g = g) → g = 1

/-- A normal series of length at most `ℓ` with nilpotent factors of class at most `c`. -/
def HasBoundedNilpotentSeries (G : Type*) [Group G] (ℓ c : ℕ) : Prop :=
  ∃ (m : ℕ) (N : ℕ → Subgroup G),
    m ≤ ℓ ∧
    N 0 = ⊥ ∧ N m = ⊤ ∧
    (∀ i ≤ m, (N i).Normal) ∧
    (∀ i < m, N i ≤ N (i + 1)) ∧
    ∀ i < m, ∃ _ : (N i).Normal,
      Group.nilpotencyClass ((N (i + 1)) ⧸ (N i).subgroupOf (N (i + 1))) ≤ c

/--
**Kourovka 17.127.**

Must such a group have a normal series of `n`-bounded length with nilpotent factors of
`(p, n, d)`-bounded nilpotency class?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_127 :
    ∀ n : ℕ, ∃ ℓ : ℕ, ∀ p d : ℕ, p.Prime →
      ∃ c : ℕ,
        ∀ (G : Type) (_ : Group G) (_ : Finite G),
          Group.IsSolvable G →
          Subgroup.derivedSeries G d = ⊥ →
          ∀ A : Subgroup (MulAut G),
            (IsMulCommutative A ∧ ∀ a : A, a ^ p = 1) →
            Nat.card A = p ^ n →
            FixedPointFree A →
              HasBoundedNilpotentSeries G ℓ c := by
  sorry

@[category test, AMS 20]
theorem bot_normal (G : Type*) [Group G] : (⊥ : Subgroup G).Normal :=
  inferInstance

@[category test, AMS 20]
theorem top_normal (G : Type*) [Group G] : (⊤ : Subgroup G).Normal :=
  inferInstance

@[category test, AMS 20]
theorem fixed_one {G : Type*} [Group G] (A : Subgroup (MulAut G)) :
    ∀ a ∈ A, a (1 : G) = 1 := by
  intro a ha
  simp

end Kourovka.«17.127»
