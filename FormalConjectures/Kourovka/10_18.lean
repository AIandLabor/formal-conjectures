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
# Kourovka Notebook Problem 10.18

*Reference:* E. I. Khukhro and V. D. Mazurov (eds.), *The Kourovka Notebook: Unsolved Problems in
Group Theory*, 10th Issue (1986), Problem 10.18 (M. J. Tomkinson, communicated by
L. A. Kurdachenko).

Let $G$ be an $FC$-group which is residually in the class of groups with finite derived subgroups.
Must $G/Z(G)$ be embeddable in a direct product of finite groups?

**Terminology note:** As in Problem 10.17 and M. J. Tomkinson, *FC-Groups* (1984), "direct product
of finite groups" means the *restricted (weak) direct product*
$\operatorname{Dr}_{i \in I} F_i \le \prod_{i \in I} F_i$ consisting of tuples with finitely
many non-identity coordinates (not the unrestricted Cartesian product $\prod_{i \in I} F_i$, into
which $G/Z(G)$ always embeds for every $FC$-group $G$).
-/

@[expose] public section

namespace Kourovka.«10_18»

/-- A group $G$ is an *$FC$-group* if every conjugacy class of $G$ is finite. -/
def IsFCGroup (G : Type*) [Group G] : Prop :=
  ∀ g : G, {h : G | ∃ x : G, x * g * x⁻¹ = h}.Finite

/-- A group $G$ is *residually in the class of groups with finite derived subgroups* if for every
non-identity element $g \in G$ there is a normal subgroup $N \trianglelefteq G$ not containing $g$
such that the derived subgroup $[G/N, G/N]$ is finite. -/
def IsResiduallyFiniteDerived (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), g ∉ N ∧ Finite (commutator (G ⧸ N))

/-- The *restricted (weak) direct product* of a family of groups $(F_i)_{i \in \iota}$, defined
as the subgroup of $\prod_{i \in \iota} F_i$ consisting of elements with finite support. -/
def restrictedDirectProduct {ι : Type*} (F : ι → Type*) [∀ i, Group (F i)] :
    Subgroup (∀ i, F i) where
  carrier := {f | {i | f i ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {f g} hf hg := (hf.union hg).subset fun i hi => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by simp [h.1, h.2])
  inv_mem' {f} hf := hf.subset fun i hi => by
    simp only [Set.mem_ofPred_eq, Pi.inv_apply, ne_eq, inv_eq_one] at hi
    exact hi

/-- A group $H$ is *embeddable in a restricted direct product of finite groups* if there exists an
injective group homomorphism from $H$ into the restricted direct product of some family of finite
groups. -/
def EmbeddableInRestrictedDirectProductOfFiniteGroups (H : Type) [Group H] : Prop :=
  ∃ (ι : Type) (F : ι → Type) (_ : ∀ i, Group (F i)) (_ : ∀ i, Finite (F i))
    (φ : H →* restrictedDirectProduct F), Function.Injective φ

/--
**Kourovka Notebook Problem 10.18** (M. J. Tomkinson, communicated by L. A. Kurdachenko).
Let $G$ be an $FC$-group which is residually in the class of groups with finite derived subgroups.
Must $G / Z(G)$ be embeddable in a (restricted) direct product of finite groups?
-/
@[category research open, question, AMS 20]
theorem kourovka_10_18 :
    ∀ (G : Type) [Group G],
      IsFCGroup G →
      IsResiduallyFiniteDerived G →
      EmbeddableInRestrictedDirectProductOfFiniteGroups (G ⧸ Subgroup.center G) := by
  sorry

end Kourovka.«10_18»
