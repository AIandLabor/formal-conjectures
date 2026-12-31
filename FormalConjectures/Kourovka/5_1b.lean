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
# Kourovka Notebook Problem 5.1(b)

*References:*
- *Unsolved Problems in Group Theory. The Kourovka Notebook*, 20th ed. (2022–2026), Problem 5.1(b)
  (V. V. Belyaev and N. F. Sesekin, 5th Issue, 1976).
-/

@[expose] public section

namespace Kourovka5_1b

/-- A group $G$ is an **$FC$-group** if every element of $G$ has only finitely many conjugates
in $G$. -/
def IsFCGroup (G : Type*) [Group G] : Prop :=
  ∀ g : G, Set.Finite { h : G | ∃ x : G, x * g * x⁻¹ = h }

/-- A group $G$ is a **minimal non-$FC$-group** if $G$ is not an $FC$-group, while every proper
subgroup of $G$ is an $FC$-group. -/
def IsMinimalNonFCGroup (G : Type*) [Group G] : Prop :=
  ¬ IsFCGroup G ∧ ∀ H : Subgroup G, H ≠ ⊤ → IsFCGroup H

/-- A group $G$ is **locally finite** if every finitely generated subgroup of $G$ is finite. -/
def IsLocallyFinite (G : Type*) [Group G] : Prop :=
  ∀ S : Finset G, Finite (Subgroup.closure (S : Set G))

/--
**Kourovka Notebook Problem 5.1(b)** (V. V. Belyaev and N. F. Sesekin, 1976):
Is every locally finite minimal non-$FC$-group distinct from its derived subgroup $[G, G]$?
-/
@[category research open, question, AMS 20]
theorem kourovka_5_1b (G : Type*) [Group G]
    (hlf : IsLocallyFinite G) (hmin : IsMinimalNonFCGroup G) :
    commutator G ≠ ⊤ := by
  sorry

end Kourovka5_1b
