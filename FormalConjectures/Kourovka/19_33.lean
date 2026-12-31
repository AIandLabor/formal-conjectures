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
# Kourovka Problem 19.33

Let $G$ be a finite group, $p$ a prime, and $P$ a Sylow $p$-subgroup of $G$.
Suppose an irreducible ordinary character $\chi$ of $G$ has degree divisible by $p$.
If the restriction $\chi_P$ has a linear constituent, then $\chi_P$ has at least $p$
different linear constituents.

*References:*
* E. Giannelli, The Kourovka Notebook, Problem 19.33.
-/

@[expose] public section

namespace Kourovka.«19.33»

/-- The linear characters of $P$ that occur as constituents of the restriction of $\rho$.
A constituent is recorded by the scalar through which each element of $P$ acts on an
invariant line. -/
def linearConstituents {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (P : Subgroup G) : Set (P → ℂ) :=
  {χ | ∃ W : Submodule ℂ V,
      Module.finrank ℂ W = 1 ∧
      (∀ g ∈ P, ∀ w ∈ W, ρ g w ∈ W) ∧
      ∀ g : P, ∀ w ∈ W, ρ g w = χ g • w}

/--
**Kourovka 19.33** (Giannelli).

If an irreducible complex representation of a finite group has degree divisible by $p$,
and its restriction to a Sylow $p$-subgroup has a linear constituent, then that
restriction has at least $p$ different linear constituents.
-/
@[category research open, question, AMS 20]
theorem kourovka_19_33 :
    ∀ (G : Type) (_ : Group G) (_ : Finite G) (p : ℕ) (_ : p.Prime)
      (P : Sylow p G) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : FiniteDimensional ℂ V) (ρ : Representation ℂ G V),
      ρ.IsIrreducible →
      p ∣ Module.finrank ℂ V →
      (linearConstituents ρ (P : Subgroup G)).Nonempty →
      p ≤ (linearConstituents ρ (P : Subgroup G)).ncard := by
  sorry

@[category test, AMS 20]
theorem empty_constituents_of_zero {G : Type*} [Group G] (P : Subgroup G) :
    linearConstituents (Representation.trivial ℂ G (Fin 0 → ℂ)) P = ∅ := by
  ext χ
  constructor
  · rintro ⟨W, hW, -, -⟩
    have : Module.finrank ℂ (Fin 0 → ℂ) = 0 := by simp
    have hle : Module.finrank ℂ W ≤ Module.finrank ℂ (Fin 0 → ℂ) :=
      Submodule.finrank_le W
    omega
  · intro h
    exact h.elim

@[category test, AMS 20]
theorem finrank_trivial_one :
    Module.finrank ℂ ℂ = 1 :=
  Module.finrank_self ℂ

@[category test, AMS 20]
theorem prime_two : Nat.Prime 2 := Nat.prime_two

end Kourovka.«19.33»
