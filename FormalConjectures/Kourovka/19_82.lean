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
# Kourovka Problem 19.82

Let $h^*(G)$ be the generalized Fitting height of a finite group $G$.
Does every finite group $G$ contain a soluble subgroup $K$ such that
$h^*(G) = h(K)$, where $h(K)$ is the Fitting height of $K$?

*References:*
* P. Shumyatsky, The Kourovka Notebook, Problem 19.82.
-/

@[expose] public section


namespace Kourovka.«19.82»

/-- The Fitting subgroup: the join of all normal nilpotent subgroups. -/
def fitting (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}

/-- A component is a subnormal quasisimple subgroup. -/
def IsComponent {G : Type*} [Group G] (Q : Subgroup G) : Prop :=
  Q.IsSubnormal ∧
  commutator Q = ⊤ ∧
  IsSimpleGroup (Q ⧸ Subgroup.center Q) ∧
  ¬ IsMulCommutative (Q ⧸ Subgroup.center Q)

/-- The layer: the join of all components. -/
def layer (G : Type*) [Group G] : Subgroup G :=
  sSup {Q : Subgroup G | IsComponent Q}

/-- The generalized Fitting subgroup $F^*(G) = F(G) E(G)$. -/
def generalizedFitting (G : Type*) [Group G] : Subgroup G :=
  fitting G ⊔ layer G

/-- Iterated generalized Fitting subgroup. -/
noncomputable def generalizedFittingSeries (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊥
  | n + 1 =>
      let N := generalizedFittingSeries G n
      haveI : Decidable N.Normal := Classical.propDecidable _
      if h : N.Normal then
        haveI := h
        (generalizedFitting (G ⧸ N)).comap (QuotientGroup.mk' N)
      else N

/-- Iterated Fitting subgroup, used for the Fitting height of a soluble group. -/
noncomputable def fittingSeries (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊥
  | n + 1 =>
      let N := fittingSeries G n
      haveI : Decidable N.Normal := Classical.propDecidable _
      if h : N.Normal then
        haveI := h
        (fitting (G ⧸ N)).comap (QuotientGroup.mk' N)
      else N

/-- Generalized Fitting height. -/
noncomputable def generalizedFittingHeight (G : Type*) [Group G] : ℕ :=
  sInf {k : ℕ | generalizedFittingSeries G k = ⊤}

/-- Fitting height. -/
noncomputable def fittingHeight (G : Type*) [Group G] : ℕ :=
  sInf {k : ℕ | fittingSeries G k = ⊤}

/--
**Kourovka 19.82** (Shumyatsky).

Does every finite group contain a soluble subgroup whose Fitting height equals
the generalized Fitting height of the group?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_82 :
    ∀ (G : Type) (_ : Group G) (_ : Finite G),
      ∃ K : Subgroup G, Group.IsSolvable K ∧
        generalizedFittingHeight G = fittingHeight K := by
  sorry

@[category test, AMS 20]
theorem bot_nilpotent (G : Type*) [Group G] : Group.IsNilpotent (⊥ : Subgroup G) :=
  inferInstance

@[category test, AMS 20]
theorem fitting_series_zero (G : Type*) [Group G] : fittingSeries G 0 = ⊥ :=
  rfl

@[category test, AMS 20]
theorem generalized_series_zero (G : Type*) [Group G] :
    generalizedFittingSeries G 0 = ⊥ :=
  rfl

end Kourovka.«19.82»
