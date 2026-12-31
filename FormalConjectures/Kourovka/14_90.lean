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
# Kourovka Problem 14.90

by G. Fernández-Alcober

Let `P` be a finite `p`-group of abundance `a` and nilpotency class `c`.
Does there exist an integer `t = t(a)` such that `γ_i(P) = ζ_{c-i+1}(P)` for `i ≥ t`?

The abundance `a` is the integer in Hall's formula for the number of conjugacy classes:
if `|P| = p^m` and `m = 2n + e` with `e = 0` or `1`, then
`k(P) = n(p^2 - 1) + p^e + a(p^2 - 1)(p - 1)`.

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 14.90.
-/

@[expose] public section

namespace Kourovka.«14.90»

/-- The number of conjugacy classes of a finite group. -/
noncomputable def conjClasses (G : Type*) [Group G] : ℕ :=
  Nat.card (ConjClasses G)

/-- Hall's abundance formula, with `|P| = p^m` and `m = 2n + e`. -/
def HasAbundance (p m n e a k : ℕ) : Prop :=
  m = 2 * n + e ∧ e ≤ 1 ∧
    k = n * (p ^ 2 - 1) + p ^ e + a * (p ^ 2 - 1) * (p - 1)

/-- `γ_i(G)`, with the convention `γ_1(G) = G`. -/
def lowerCentralTerm (G : Type*) [Group G] (i : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries (i - 1)

/-- `ζ_j(G)`, with `ζ_0(G) = 1`. Natural subtraction sends a negative index to `0`. -/
def upperCentralTerm (G : Type*) [Group G] (j : ℕ) : Subgroup G :=
  Subgroup.upperCentralSeries G j

/--
**Kourovka 14.90.**

For every abundance `a`, is there an integer `t`, depending only on `a`, such that every finite
`p`-group of abundance `a` and nilpotency class `c` satisfies `γ_i = ζ_{c-i+1}` for all `i ≥ t`?
-/
@[category research open, question, AMS 20]
theorem kourovka_14_90 :
    ∀ a : ℕ, ∃ t : ℕ, ∀ (p : ℕ), p.Prime →
      ∀ (P : Type) (_ : Group P) (_ : Finite P) (m n e c : ℕ),
        Nat.card P = p ^ m →
        HasAbundance p m n e a (conjClasses P) →
        Group.nilpotencyClass P = c →
        ∀ i : ℕ, t ≤ i → 1 ≤ i →
          lowerCentralTerm P i = upperCentralTerm P (c + 1 - i) := by
  sorry

/-- The lower central term of index 1 is the whole group. -/
@[category test, AMS 20]
theorem lowerCentralTerm_one (G : Type*) [Group G] :
    lowerCentralTerm G 1 = ⊤ := by
  simp [lowerCentralTerm, Subgroup.lowerCentralSeries_zero]

/-- The upper central term of index 0 is trivial. -/
@[category test, AMS 20]
theorem upperCentralTerm_zero (G : Type*) [Group G] :
    upperCentralTerm G 0 = ⊥ := by
  simp [upperCentralTerm, Subgroup.upperCentralSeries_zero]

/-- The identity has one conjugacy class. -/
@[category test, AMS 20]
theorem conjClasses_punit : conjClasses PUnit = 1 := by
  classical
  simp [conjClasses, Nat.card_eq_fintype_card]
  decide

end Kourovka.«14.90»
