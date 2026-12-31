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
# Kourovka Problem 19.72

Let $\mathcal{S}$ be the class of nondiscrete compactly generated topologically simple
totally disconnected locally compact groups. Can every element of a group in
$\mathcal{S}$ have trivial contraction group?

The contraction group of $g$ is the set of elements $x$ such that $g^n x g^{-n}$ tends
to the identity as $n$ tends to infinity.

*References:*
* C. Reid, The Kourovka Notebook, Problem 19.72.
-/

@[expose] public section

namespace Kourovka.«19.72»

/-- A topological group is compactly generated when a compact subset generates it. -/
def CompactlyGenerated (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤

/-- A topological group is topologically simple when it is nontrivial and has no nontrivial
proper closed normal subgroup. -/
def TopologicallySimple (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  Nontrivial G ∧ ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → N = ⊥ ∨ N = ⊤

/-- The contraction group of `g`. -/
def ContractionGroup (G : Type*) [Group G] [TopologicalSpace G] (g : G) : Set G :=
  {x | Filter.Tendsto (fun n : ℕ => g ^ n * x * (g ^ n)⁻¹) Filter.atTop (nhds 1)}

/-- Every element has trivial contraction group. -/
def EveryContractionTrivial (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ g : G, ContractionGroup G g = {1}

/--
**Kourovka 19.72.**

Can a nondiscrete compactly generated topologically simple totally disconnected locally
compact group have every element of trivial contraction group?
-/
@[category research open, question, AMS 20 22]
theorem kourovka_19_72 :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : TotallyDisconnectedSpace G),
      ¬ DiscreteTopology G ∧ CompactlyGenerated G ∧ TopologicallySimple G ∧
        EveryContractionTrivial G := by
  sorry

/-- The identity belongs to every contraction group. -/
@[category test, AMS 22]
theorem one_mem_contraction (G : Type*) [Group G] [TopologicalSpace G] (g : G) :
    (1 : G) ∈ ContractionGroup G g := by
  simp [ContractionGroup]
  exact tendsto_const_nhds

/-- The whole group is closed. -/
@[category test, AMS 22]
theorem univ_closed (G : Type*) [TopologicalSpace G] : IsClosed (Set.univ : Set G) :=
  isClosed_univ

/-- A compact group is compactly generated. -/
@[category test, AMS 20 22]
theorem compact_compactlyGenerated (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] :
    CompactlyGenerated G :=
  ⟨Set.univ, isCompact_univ, by simp⟩

/-- If every contraction group is trivial, then the contraction group of the identity is trivial. -/
@[category test, AMS 22]
theorem contraction_one_of_every {G : Type*} [Group G] [TopologicalSpace G]
    (h : EveryContractionTrivial G) : ContractionGroup G (1 : G) = {1} :=
  h 1

end Kourovka.«19.72»
