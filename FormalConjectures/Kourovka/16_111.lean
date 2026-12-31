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
# Kourovka Problem 16.111

Must an infinite simple periodic group with a dihedral Sylow (2)-subgroup be isomorphic
to (L_2(P)) for a locally finite field (P) of odd characteristic?

*References:*
* V. P. Shunkov, The Kourovka Notebook, Problem 16.111.
-/

@[expose] public section

namespace Kourovka.«16.111»

open scoped MatrixGroups

/-- A Sylow (2)-subgroup, for a possibly infinite group, is a maximal (2)-subgroup. -/
def IsSylowTwo {G : Type*} [Group G] (S : Subgroup G) : Prop :=
  IsPGroup 2 S ∧ ∀ T : Subgroup G, IsPGroup 2 T → S ≤ T → S = T

/-- A finite dihedral group of order (2m), (m \ge 2). -/
def IsFiniteDihedral {G : Type*} [Group G] (S : Subgroup G) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ Nonempty (S ≃* DihedralGroup m)

/-- A field is locally finite when every finite subset generates a finite subfield. -/
def IsLocallyFiniteField (P : Type*) [Field P] : Prop :=
  ∀ s : Finset P, Finite (Subfield.closure (s : Set P))

/--
**Kourovka 16.111.**

Must an infinite simple periodic group with a dihedral Sylow (2)-subgroup be isomorphic
to (L_2(P) = \mathrm{PSL}(2,P)) for some locally finite field (P) of odd characteristic?
-/
@[category research open, question, AMS 20]
theorem kourovka_16_111
    (G : Type) [Group G] [Infinite G] [IsSimpleGroup G]
    (hper : ∀ g : G, IsOfFinOrder g)
    (hSyl : ∃ S : Subgroup G, IsSylowTwo S ∧ IsFiniteDihedral S) :
    ∃ (P : Type) (_ : Field P), IsLocallyFiniteField P ∧ ringChar P ≠ 2 ∧
      Nonempty (G ≃* PSL(2, P)) := by
  sorry

/-- A finite (2)-group is a (2)-group. -/
@[category test, AMS 20]
theorem bot_isPGroup (G : Type*) [Group G] : IsPGroup 2 (⊥ : Subgroup G) :=
  IsPGroup.of_bot

/-- The trivial subgroup is finite. -/
@[category test, AMS 20]
theorem bot_finite (G : Type*) [Group G] : Finite (⊥ : Subgroup G) :=
  inferInstance

/-- The identity has finite order. -/
@[category test, AMS 20]
theorem one_isOfFinOrder (G : Type*) [Group G] : IsOfFinOrder (1 : G) :=
  IsOfFinOrder.one

/-- A prime field of odd characteristic is locally finite. -/
@[category test, AMS 12]
theorem zmod_locallyFinite (p : ℕ) [Fact p.Prime] : IsLocallyFiniteField (ZMod p) := by
  intro s
  infer_instance

end Kourovka.«16.111»
