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
# Kourovka Problem 16.108

Do the braid groups $B_n$, for $n > 4$, have non-elementary hyperbolic factor groups?

A hyperbolic group is elementary when it is virtually cyclic. A factor group is a quotient
by a normal subgroup.

*References:*
* V. E. Shpilrain, The Kourovka Notebook, Problem 16.108.
-/

@[expose] public section

namespace Kourovka.«16.108»

/-- The relators of the braid group $B_n$ on the generators $\sigma_0,\dots,\sigma_{n-2}$:
$\sigma_i\sigma_j=\sigma_j\sigma_i$ for $j\geqslant i+2$, and
$\sigma_i\sigma_{i+1}\sigma_i=\sigma_{i+1}\sigma_i\sigma_{i+1}$. -/
def braidRelators (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | ∃ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∧
      r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹} ∪
    {r | ∃ i j : Fin (n - 1), (i : ℕ) + 1 = j ∧
      r = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹}

/-- The braid group $B_n$ on $n$ strands. -/
abbrev BraidGroup (n : ℕ) : Type := PresentedGroup (braidRelators n)

/-- A group is virtually cyclic when it has a cyclic subgroup of finite index. -/
def IsVirtuallyCyclic (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsCyclic H

/-- A non-elementary hyperbolic group is hyperbolic and not virtually cyclic. -/
def IsNonElementaryHyperbolic (G : Type*) [Group G] : Prop :=
  Group.IsHyperbolic G ∧ ¬ IsVirtuallyCyclic G

/-- $Q$ is a factor group of $G$. -/
def IsFactorGroup (G Q : Type*) [Group G] [Group Q] : Prop :=
  ∃ f : G →* Q, Function.Surjective f

/--
**Kourovka 16.108.**

Do the braid groups $B_n$, for $n > 4$, have non-elementary hyperbolic factor groups?
-/
@[category research open, question, AMS 20]
theorem kourovka_16_108 :
    ∀ n : ℕ, 4 < n →
      ∃ (Q : Type) (_ : Group Q),
        IsFactorGroup (BraidGroup n) Q ∧ IsNonElementaryHyperbolic Q := by
  sorry

/-- The braid relation holds in $B_n$. -/
@[category test, AMS 20]
theorem braid_relation {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    (PresentedGroup.of i * PresentedGroup.of j * PresentedGroup.of i : BraidGroup n) =
      PresentedGroup.of j * PresentedGroup.of i * PresentedGroup.of j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr ⟨i, j, h, rfl⟩)

/-- Every group is a factor group of itself. -/
@[category test, AMS 20]
theorem factor_self (G : Type*) [Group G] : IsFactorGroup G G :=
  ⟨MonoidHom.id G, Function.surjective_id⟩

/-- A cyclic group is virtually cyclic. -/
@[category test, AMS 20]
theorem virtuallyCyclic_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    IsVirtuallyCyclic G :=
  ⟨⊤, inferInstance, inferInstance⟩

/-- A virtually cyclic group is not non-elementary hyperbolic. -/
@[category test, AMS 20]
theorem not_nonElementary_of_virtuallyCyclic (G : Type*) [Group G]
    (h : IsVirtuallyCyclic G) : ¬ IsNonElementaryHyperbolic G :=
  fun hG => hG.2 h

end Kourovka.«16.108»
