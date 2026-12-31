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
# Kourovka Problem 13.20

Is the generating series of the growth function of every finitely generated group with
one defining relation an algebraic function, or even a rational function?

*References:*
* R. I. Grigorchuk, The Kourovka Notebook, Problem 13.20.
-/

@[expose] public section

namespace Kourovka.«13.20»

/-- A finitely generated group with one defining relation: a quotient of a finite-rank
free group by the normal closure of a single element. -/
def IsOneRelator (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (r : FreeGroup (Fin n)),
    Nonempty (G ≃* FreeGroup (Fin n) ⧸ Subgroup.normalClosure ({r} : Set (FreeGroup (Fin n))))

/-- Word length with respect to a finite generating set, allowing inverses. -/
noncomputable def wordLength {G : Type*} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {k | ∃ l : List G, l.length = k ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = g}

/-- The spherical growth function: the number of elements of word length `n`. -/
noncomputable def growth {G : Type*} [Group G] (S : Finset G) (n : ℕ) : ℕ :=
  Set.ncard {g : G | wordLength S g = n}

/-- The growth series. -/
noncomputable def growthSeries {G : Type*} [Group G] (S : Finset G) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (growth S n : ℚ)

/-- A power series is rational when it is the quotient of two polynomials. -/
def IsRationalSeries (f : PowerSeries ℚ) : Prop :=
  ∃ p q : Polynomial ℚ, q ≠ 0 ∧ f * (q : PowerSeries ℚ) = (p : PowerSeries ℚ)

/-- A power series is algebraic over the rational function field when it satisfies a
nontrivial polynomial equation with polynomial coefficients. -/
def IsAlgebraicSeries (f : PowerSeries ℚ) : Prop :=
  ∃ P : Polynomial (Polynomial ℚ), P ≠ 0 ∧
    Polynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom) f P = 0

/--
**Kourovka 13.20.**

Is the growth series of every finitely generated group with one defining relation
algebraic, or even rational, for some finite generating set?
-/
@[category research open, question, AMS 20]
theorem kourovka_13_20 (G : Type) [Group G] [Group.FG G] (h : IsOneRelator G) :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
      IsAlgebraicSeries (growthSeries S) := by
  sorry

/-- The constant series `1` is rational. -/
@[category test, AMS 13]
theorem one_rational : IsRationalSeries (1 : PowerSeries ℚ) := by
  exact ⟨1, 1, by simp, by simp⟩

/-- The empty product is the identity. -/
@[category test, AMS 20]
theorem nil_prod (G : Type*) [Group G] : ([] : List G).prod = 1 := by
  simp

/-- The identity belongs to the normal closure of any set containing it. -/
@[category test, AMS 20]
theorem one_mem_normalClosure (G : Type*) [Group G] (s : Set G) :
    (1 : G) ∈ Subgroup.normalClosure s :=
  Subgroup.one_mem _

/-- Word length of the identity is zero. -/
@[category test, AMS 20]
theorem wordLength_one {G : Type*} [Group G] (S : Finset G) : wordLength S (1 : G) = 0 := by
  apply Nat.sInf_eq_zero.mpr
  exact Or.inl ⟨[], rfl, by simp, by simp⟩

end Kourovka.«13.20»
