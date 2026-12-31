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
# Gao's theorem for nonabelian groups

by Matt DeVos

For a finite group `G`, `s G` is the smallest integer such that every sequence of that length has a
nonempty subsequence whose terms multiply to `1` in some order, and `s' G` is the smallest integer
such that every sequence of that length has a subsequence of length `|G|` whose terms multiply to `1`
in some order.

The conjecture is that `s' G = s G + |G| - 1` for every finite group. Gao proved this for abelian groups.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/gaos_theorem_for_nonabelian_groups)
-/

@[expose] public section

namespace GaoNonabelian

variable {G : Type*} [Group G]

/-- The terms of `t` multiply to `1` after some reordering. -/
def ProductOneInSomeOrder (t : List G) : Prop :=
  ∃ u : List G, u.Perm t ∧ u.prod = 1

/-- `s` has a nonempty sublist whose terms multiply to `1` in some order. -/
def HasNonemptyProductOneSublist (s : List G) : Prop :=
  ∃ t : List G, t.Sublist s ∧ t ≠ [] ∧ ProductOneInSomeOrder t

/-- `s` has a sublist of length `n` whose terms multiply to `1` in some order. -/
def HasProductOneSublistOfLength (s : List G) (n : ℕ) : Prop :=
  ∃ t : List G, t.Sublist s ∧ t.length = n ∧ ProductOneInSomeOrder t

/-- The smallest length forcing a nonempty product-one subsequence, in some order. -/
noncomputable def s (G : Type*) [Group G] [Fintype G] : ℕ :=
  sInf {n : ℕ | ∀ seq : List G, n ≤ seq.length → HasNonemptyProductOneSublist seq}

/-- The smallest length forcing a product-one subsequence of length `|G|`, in some order. -/
noncomputable def s' (G : Type*) [Group G] [Fintype G] : ℕ :=
  sInf {n : ℕ | ∀ seq : List G, n ≤ seq.length → HasProductOneSublistOfLength seq (Fintype.card G)}

/--
**Gao's theorem for nonabelian groups.**

For every finite group `G`, `s' G = s G + |G| - 1`.
-/
@[category research open, AMS 11 20]
theorem gao_nonabelian (G : Type*) [Group G] [Fintype G] :
    s' G = s G + Fintype.card G - 1 := by
  sorry

/-- The singleton list `[1]` multiplies to `1`. -/
@[category test, AMS 20]
theorem singleton_one : ProductOneInSomeOrder ([1] : List G) := by
  exact ⟨[1], List.Perm.refl _, by simp⟩

/-- A list containing `1` has a nonempty product-one sublist. -/
@[category test, AMS 20]
theorem has_nonempty_of_mem_one {seq : List G} (h : (1 : G) ∈ seq) :
    HasNonemptyProductOneSublist seq := by
  refine ⟨[1], ?_, by simp, singleton_one⟩
  exact List.singleton_sublist.2 h

/-- A finite group is nonempty. -/
@[category test, AMS 20]
theorem card_pos (G : Type*) [Group G] [Fintype G] : 0 < Fintype.card G :=
  Fintype.card_pos

end GaoNonabelian
