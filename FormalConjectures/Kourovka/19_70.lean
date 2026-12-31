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
# Kourovka Problem 19.70

Let $\mathcal{S}$ be the class of nondiscrete compactly generated topologically simple
totally disconnected locally compact groups. Let $G$ be a non-elementary second countable
totally disconnected locally compact group. Is there a compactly generated closed subgroup
$H \le G$ such that $H$ has a continuous quotient in $\mathcal{S}$?

*References:*
* P. Wesolek and P.-E. Caprace, The Kourovka Notebook, Problem 19.70.
-/

@[expose] public section

namespace Kourovka.«19.70»

def CompactlyGenerated (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤

def TopologicallySimple (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  Nontrivial G ∧ ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → N = ⊥ ∨ N = ⊤

/-- Wesolek's elementary class: the smallest class of second countable tdlc groups that
contains the countable discrete groups and the compact groups, and is closed under
extensions and directed unions of open subgroups. -/
inductive Elementary : ∀ (G : Type) [Group G] [TopologicalSpace G], Prop
  | discrete (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Countable G] :
      Elementary G
  | compact (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
      [TotallyDisconnectedSpace G] [SecondCountableTopology G] :
      Elementary G
  | extension (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (N : Subgroup G) [N.Normal] (_hclosed : IsClosed (N : Set G))
      (_hN : Elementary N) (_hQ : Elementary (G ⧸ N)) :
      Elementary G
  | directedUnion (G : Type) [Group G] [TopologicalSpace G]
      (ι : Type) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
      (O : ι → Subgroup G) (_hopen : ∀ i, IsOpen (O i : Set G))
      (_hdir : ∀ i j, ∃ k, O i ≤ O k ∧ O j ≤ O k)
      (_hunion : ∀ g : G, ∃ i, g ∈ O i)
      (_hO : ∀ i, Elementary (O i)) :
      Elementary G

/-- `H` has a continuous quotient in the class of nondiscrete compactly generated
topologically simple tdlc groups. -/
def HasContinuousQuotientInS (H : Type*) [Group H] [TopologicalSpace H] : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q)
    (_ : LocallyCompactSpace Q) (_ : TotallyDisconnectedSpace Q) (f : H →* Q),
    Continuous f ∧ Function.Surjective f ∧ ¬ DiscreteTopology Q ∧
      CompactlyGenerated Q ∧ TopologicallySimple Q

/--
**Kourovka 19.70.**

Does every non-elementary second countable totally disconnected locally compact group
have a compactly generated closed subgroup with a continuous quotient in the class of
nondiscrete compactly generated topologically simple tdlc groups?
-/
@[category research open, question, AMS 20 22]
theorem kourovka_19_70
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    (hG : ¬ Elementary G) :
    ∃ H : Subgroup G, IsClosed (H : Set G) ∧ CompactlyGenerated H ∧
      HasContinuousQuotientInS H := by
  sorry

/-- A countable discrete group is elementary. -/
@[category test, AMS 22]
theorem discrete_elementary (G : Type) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Countable G] : Elementary G :=
  Elementary.discrete G

/-- A compact second countable totally disconnected group is elementary. -/
@[category test, AMS 22]
theorem compact_elementary (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [SecondCountableTopology G] : Elementary G :=
  Elementary.compact G

/-- The whole group is closed. -/
@[category test, AMS 22]
theorem univ_closed (G : Type*) [TopologicalSpace G] : IsClosed (Set.univ : Set G) :=
  isClosed_univ

/-- A compact group is compactly generated. -/
@[category test, AMS 20 22]
theorem compact_compactlyGenerated (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] :
    CompactlyGenerated G :=
  ⟨Set.univ, isCompact_univ, by simp⟩

end Kourovka.«19.70»
