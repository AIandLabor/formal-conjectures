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
# Kourovka Problem 15.20

An infinite transitive permutation group is barely transitive if every proper subgroup
has only finite orbits. Can a locally finite barely transitive group coincide with its
derived subgroup?

*References:*
* B. Hartley, The Kourovka Notebook, Problem 15.20.
-/

@[expose] public section

namespace Kourovka.«15.20»

/-- The orbit of `x` under a subgroup `H`. -/
def orbitOf {G Ω : Type*} [Group G] [MulAction G Ω] (H : Subgroup G) (x : Ω) : Set Ω :=
  {y | ∃ h : H, (h : G) • x = y}

/-- An infinite transitive permutation group in which every proper subgroup has only finite orbits. -/
def IsBarelyTransitive {G Ω : Type*} [Group G] [MulAction G Ω] : Prop :=
  Infinite G ∧
    MulAction.IsPretransitive G Ω ∧
    (∀ g : G, (∀ x : Ω, g • x = x) → g = 1) ∧
    ∀ H : Subgroup G, H ≠ ⊤ → ∀ x : Ω, (orbitOf H x).Finite

/-- Every finitely generated subgroup is finite. -/
def IsLocallyFinite (G : Type*) [Group G] : Prop :=
  ∀ S : Finset G, (Subgroup.closure (S : Set G) : Set G).Finite

/--
**Kourovka 15.20.**

Can a locally finite barely transitive group coincide with its derived subgroup?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_20 :
    ∃ (G Ω : Type) (_ : Group G) (_ : MulAction G Ω),
      IsBarelyTransitive (G := G) (Ω := Ω) ∧ IsLocallyFinite G ∧ commutator G = ⊤ := by
  sorry

/-- The orbit of a point under the trivial subgroup is a singleton. -/
@[category test, AMS 20]
theorem orbit_bot {G Ω : Type*} [Group G] [MulAction G Ω] (x : Ω) :
    orbitOf (⊥ : Subgroup G) x = {x} := by
  ext y
  constructor
  · rintro ⟨h, hh⟩
    have : (h : G) = 1 := by
      exact Subgroup.mem_bot.mp h.property
    simp [this] at hh
    simp [hh]
  · intro hy
    simp at hy
    subst hy
    exact ⟨1, by simp⟩

/-- A singleton orbit is finite. -/
@[category test, AMS 20]
theorem singleton_orbit_finite {Ω : Type*} (x : Ω) : ({x} : Set Ω).Finite :=
  Set.finite_singleton x

/-- The trivial subgroup is finite. -/
@[category test, AMS 20]
theorem bot_finite (G : Type*) [Group G] : ((⊥ : Subgroup G) : Set G).Finite :=
  Set.finite_singleton 1

end Kourovka.«15.20»
