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
# Kourovka Problem 15.16

Do there exist groups whose rate of growth is $e^{\sqrt{n}}$
in the whole class of finitely generated groups?

*References:*
* L. Bartholdi, R. I. Grigorchuk and Z. Šunik, The Kourovka Notebook, Problem 15.16(b).
-/

@[expose] public section

namespace Kourovka.«15.16»

/-- Word length with respect to a finite generating set, allowing inverses. -/
noncomputable def wordLength {G : Type*} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {k | ∃ l : List G, l.length = k ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = g}

/-- The cumulative growth function: the number of elements of word length at most `n`. -/
noncomputable def growth {G : Type*} [Group G] (S : Finset G) (n : ℕ) : ℕ :=
  Set.ncard {g : G | wordLength S g ≤ n}

/-- The growth rate is `e^{√n}` when `log γ(n) / √n` tends to a positive constant. -/
def HasSqrtExponentialGrowth {G : Type*} [Group G] (S : Finset G) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto (fun n : ℕ => Real.log (growth S n) / Real.sqrt n) Filter.atTop (nhds c)

/--
**Kourovka 15.16(b).**

Does there exist a finitely generated group whose growth rate is `e^{√n}`?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_16_b :
    ∃ (G : Type) (_ : Group G) (S : Finset G),
      Subgroup.closure (S : Set G) = ⊤ ∧ HasSqrtExponentialGrowth S := by
  sorry

/-- The identity has word length zero. -/
@[category test, AMS 20]
theorem wordLength_one {G : Type*} [Group G] (S : Finset G) : wordLength S (1 : G) = 0 := by
  apply Nat.sInf_eq_zero.mpr
  exact Or.inl ⟨[], rfl, by simp, by simp⟩

/-- The identity is counted by every cumulative growth function. -/
@[category test, AMS 20]
theorem one_mem_growth {G : Type*} [Group G] (S : Finset G) (n : ℕ) :
    (1 : G) ∈ {g : G | wordLength S g ≤ n} := by
  simp [wordLength_one]

/-- The empty product is the identity. -/
@[category test, AMS 20]
theorem nil_prod (G : Type*) [Group G] : ([] : List G).prod = 1 := by
  simp

/-- The square root of zero is zero. -/
@[category test, AMS 26]
theorem sqrt_zero : Real.sqrt 0 = 0 := Real.sqrt_zero

end Kourovka.«15.16»
