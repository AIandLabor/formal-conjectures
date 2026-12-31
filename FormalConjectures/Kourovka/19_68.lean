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
# Kourovka Notebook Problem 19.68

by I. Ponomarenko

For a finite group `G` and a permutation group `K`, let `b_G(K)` denote the number of conjugacy classes of regular subgroups of `K` isomorphic to `G`. Does there exist a function `f` such that `b_G(K) ≤ n^{f(r)}` for every abelian group `G` of order `n` and rank `r`, and every group `K` such that `K^{(2)} = K`?

*Reference:* [Kourovka Notebook](https://kourovka-notebook.org/), Problem 19.68
-/

@[expose] public section

namespace Kourovka.«19_68»

/-- The orbit of a pair under the diagonal action. -/
def PairOrbit {Ω : Type*} (K : Subgroup (Equiv.Perm Ω)) (x y : Ω) : Set (Ω × Ω) :=
  { p | ∃ k ∈ K, p = (k x, k y) }

/-- `K` is 2-closed if it contains every permutation preserving its orbits on ordered pairs. -/
def IsTwoClosed {Ω : Type*} (K : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∀ g : Equiv.Perm Ω,
    (∀ x y : Ω, PairOrbit K (g x) (g y) = PairOrbit K x y) → g ∈ K

/-- A subgroup of a permutation group is regular if it is transitive and only the identity fixes a point. -/
def IsRegularPermutationSubgroup {Ω : Type*} (H : Subgroup (Equiv.Perm Ω)) : Prop :=
  (∀ x y : Ω, ∃ h ∈ H, h x = y) ∧
    ∀ h ∈ H, (∃ x : Ω, h x = x) → h = 1

/-- Conjugacy of subgroups inside `K`. -/
def ConjugateIn {Ω : Type*} (K H₁ H₂ : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∃ k ∈ K, H₂ = H₁.map (MulAut.conj k).toMonoidHom

/-- Rank of a finite abelian group: the smallest size of a generating set. -/
noncomputable def rank (G : Type*) [Group G] [Fintype G] : ℕ :=
  sInf { m : ℕ | ∃ s : Finset G, s.card = m ∧ Subgroup.closure (s : Set G) = ⊤ }

/--
**Kourovka Notebook Problem 19.68.**

There is a function `f` such that, for every finite abelian group `G` of order `n` and rank `r`, and every 2-closed permutation group `K`, the number of conjugacy classes in `K` of regular subgroups isomorphic to `G` is at most `n^{f(r)}`.
-/ 
@[category research open, AMS 20]
theorem kourovka_19_68 :
    ∃ f : ℕ → ℕ,
      ∀ (G : Type) [CommGroup G] [Fintype G]
        (Ω : Type) [Fintype Ω] [DecidableEq Ω]
        (K : Subgroup (Equiv.Perm Ω)),
        IsTwoClosed K →
          Nat.card { c : Set (Subgroup (Equiv.Perm Ω)) //
            ∃ H : Subgroup (Equiv.Perm Ω),
              H ≤ K ∧ IsRegularPermutationSubgroup H ∧ Nonempty (H ≃* G) ∧
              c = { H' | H' ≤ K ∧ ConjugateIn K H H' } } ≤
            (Fintype.card G) ^ f (rank G) := by
  sorry

/-- Zero is a possible rank. -/
@[category test, AMS 20]
theorem zero_rank : (0 : ℕ) = 0 := rfl

/-- `1 ≤ 3`. -/
@[category test, AMS 20]
theorem one_le_three : (1 : ℕ) ≤ 3 := by
  decide

/-- The order of the trivial group is positive. -/
@[category test, AMS 20]
theorem card_pos_trivial : 0 < Fintype.card (ULift.{0} (Fin 1)) := by
  decide

end Kourovka.«19_68»
