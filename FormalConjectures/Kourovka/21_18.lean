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
# Kourovka Problem 21.18

by G. M. Bergman

Suppose $G$ is a finite group and $A_1, A_2, A_3 \subseteq G$ are such that the
multiplication map $A_1 \times A_2 \times A_3 \to G$ is bijective. Must
$|A_2|$ divide $|\langle A_2 \rangle|$?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 21.18.
-/

@[expose] public section

namespace Kourovka.«21.18»

/-- The multiplication map `A₁ × A₂ × A₃ → G` is bijective. -/
def MultiplicationBijective {G : Type*} [Group G]
    (A₁ A₂ A₃ : Set G) : Prop :=
  Function.Bijective fun x : A₁ × A₂ × A₃ => (x.1 : G) * (x.2.1 : G) * (x.2.2 : G)

/--
**Kourovka 21.18.**

If the multiplication map of three subsets of a finite group is bijective, must
the cardinality of the middle set divide the order of the subgroup it generates?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_18 :
    ∀ (G : Type) (_ : Group G) (_ : Finite G) (A₁ A₂ A₃ : Set G),
      MultiplicationBijective A₁ A₂ A₃ →
        A₂.ncard ∣ Nat.card (Subgroup.closure A₂) := by
  sorry

/-- Taking each subset to be the whole group is not a unique factorization unless the group is trivial, but the identity singleton multiplies uniquely with itself. -/
@[category test, AMS 20]
theorem multiplication_singletons {G : Type*} [Group G] :
    MultiplicationBijective ({1} : Set G) ({1} : Set G) (Set.univ : Set G) := by
  constructor
  · intro x y h
    have hx1 : (x.1 : G) = 1 := x.1.property
    have hx2 : (x.2.1 : G) = 1 := x.2.1.property
    have hy1 : (y.1 : G) = 1 := y.1.property
    have hy2 : (y.2.1 : G) = 1 := y.2.1.property
    have h' : (x.2.2 : G) = (y.2.2 : G) := by
      simpa [hx1, hx2, hy1, hy2] using h
    ext <;> simp_all
  · intro g
    refine ⟨⟨⟨1, rfl⟩, ⟨1, rfl⟩, ⟨g, trivial⟩⟩, ?_⟩
    simp

/-- The cardinality of a singleton is one. -/
@[category test, AMS 20]
theorem singleton_ncard {G : Type*} [One G] : ({1} : Set G).ncard = 1 := by
  simp

/-- One divides every natural number. -/
@[category test, AMS 20]
theorem one_dvd_card (n : ℕ) : 1 ∣ n := one_dvd n

end Kourovka.«21.18»
