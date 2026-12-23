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
# Finite presentability of automorphism groups of free metabelian groups

Let $M_n$ be the free metabelian group of rank $n$, the quotient of the free group on $n$
generators by its second derived subgroup. Roman'kov asked whether $\operatorname{Aut}(M_n)$ is
finitely presented for every $n \ge 4$. Bachmuth and Mochizuki proved that $\operatorname{Aut}(M_n)$
is finitely generated for $n \ge 4$, and that every automorphism of $M_n$ is induced by an
automorphism of the free group of rank $n$. Finite presentability remains open.

The same question is Problem 11.87 of the Kourovka Notebook and Problem M2 in the
Kapovich–Myasnikov–Shpilrain list of open problems on infinite groups.

*References:*
- [Kou] E. I. Khukhro and V. D. Mazurov, eds., *The Kourovka Notebook*, 21st ed., 2026.
  arXiv:1401.0300v52. Problem 11.87.
- [KMS26] I. Kapovich, A. Myasnikov and V. Shpilrain, *Combinatorial Group Theory: Open
  Problems on Infinite Groups*, De Gruyter, 2026. Problem M2.
- [BM85] S. Bachmuth and H. Mochizuki, *$\operatorname{Aut}(F) \to \operatorname{Aut}(F/F'')$ is surjective for
  free group $F$ of rank $\ge 4$*, Trans. Amer. Math. Soc. **292** (1985), 81–101.
-/

@[expose] public section

namespace FreeMetabelianAutomorphismFinitePresentation

/-- The free metabelian group of rank `n`: the free group on `n` generators modulo its second
derived subgroup. -/
abbrev FreeMetabelianGroup (n : ℕ) :=
  FreeGroup (Fin n) ⧸ Subgroup.derivedSeries (FreeGroup (Fin n)) 2

/-- The second derived subgroup of a group is normal. -/
@[category test, AMS 20]
theorem derivedSeries_two_normal (G : Type*) [Group G] :
    (Subgroup.derivedSeries G 2).Normal :=
  Subgroup.derivedSeries_normal (G := G) 2

/-- The free metabelian group of rank `n` is metabelian: its second derived subgroup is trivial. -/
@[category test, AMS 20]
theorem freeMetabelianGroup_derivedSeries_two (n : ℕ) :
    Subgroup.derivedSeries (FreeMetabelianGroup n) 2 = ⊥ := by
  have hsurj := QuotientGroup.mk'_surjective (Subgroup.derivedSeries (FreeGroup (Fin n)) 2)
  rw [← Subgroup.map_derivedSeries_eq hsurj 2, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

/-- The free group of rank `1` is cyclic, so its commutator subgroup is trivial. -/
@[category test, AMS 20]
theorem freeGroup_fin_one_commutator :
    commutator (FreeGroup (Fin 1)) = ⊥ := by
  have : IsCyclic (FreeGroup (Fin 1)) := inferInstance
  have : IsMulCommutative (FreeGroup (Fin 1)) := inferInstance
  exact commutator_eq_bot (G := FreeGroup (Fin 1))

/-- The free metabelian group of rank `0` is a subsingleton. -/
@[category test, AMS 20]
theorem freeMetabelianGroup_zero_subsingleton :
    Subsingleton (FreeMetabelianGroup 0) := by
  have : Unique (FreeGroup (Fin 0)) := inferInstance
  refine ⟨fun x y => ?_⟩
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact congrArg _ (Subsingleton.elim _ _)

/-- Every finite group is finitely presented. -/
@[category test, AMS 20]
theorem finite_group_isFinitelyPresented (G : Type*) [Group G] [Finite G] :
    Group.IsFinitelyPresented G :=
  inferInstance

/--
Kourovka Notebook Problem 11.87. Is the automorphism group of the free metabelian group of
rank $n$ finitely presented for every $n \ge 4$?
-/
@[category research open, question, AMS 20]
theorem kourovka_11_87 (n : ℕ) (hn : 4 ≤ n) :
    Group.IsFinitelyPresented (MulAut (FreeMetabelianGroup n)) := by
  sorry

end FreeMetabelianAutomorphismFinitePresentation
