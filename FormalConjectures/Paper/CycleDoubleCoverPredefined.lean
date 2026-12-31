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
# Cycle double covers containing predefined 2-regular subgraphs

Let $G$ be a 2-connected cubic graph and let $S$ be a 2-regular subgraph such that
$G - E(S)$ is connected. Then $G$ has a cycle double cover which contains $S$,
that is, all cycles of $S$.

*Reference:* [Open Problem Garden, Cycle Double Covers Containing Predefined 2-Regular Subgraphs](https://openproblemgarden.org/op/cycle_double_covers_containing_predefined_2_regular_subgraphs)
-/

@[expose] public section

namespace CycleDoubleCoverPredefined

/-- A cycle, recorded by its edge set: the subgraph formed by those edges is connected and 2-regular. -/
def IsCycleEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ C, e ∈ G.edgeSet) ∧
    (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Connected ∧
    ∀ v, (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).degree v = 0 ∨
      (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).degree v = 2

/-- The components of a 2-regular subgraph are its cycles. A cycle of `S` is a cycle whose edges lie in `S`. -/
def ContainsCyclesOf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : SimpleGraph V) (cover : List (Finset (Sym2 V))) : Prop :=
  ∀ C : Finset (Sym2 V), IsCycleEdges G C → (∀ e ∈ C, e ∈ S.edgeSet) → C ∈ cover

/-- A cycle double cover: a finite collection of cycles such that every edge lies in exactly two of them. -/
def IsCycleDoubleCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (cover : List (Finset (Sym2 V))) : Prop :=
  (∀ C ∈ cover, IsCycleEdges G C) ∧
    ∀ e ∈ G.edgeSet, (cover.filter fun C => e ∈ C).length = 2

/-- `G - E(S)` is connected. -/
def DeleteEdgesConnected {V : Type*} (G S : SimpleGraph V) : Prop :=
  (G \ S).Connected

/--
**Cycle double covers containing predefined 2-regular subgraphs.**

If `G` is a 2-connected cubic graph and `S` is a 2-regular subgraph such that
deleting the edges of `S` leaves a connected graph, does `G` have a cycle double
cover containing every cycle of `S`?
-/
@[category research open, question, AMS 5]
theorem cycle_double_cover_predefined :
    ∀ (n : ℕ) (G S : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel S.Adj],
      G.Connected →
      (∀ v, (G.induce {x | x ≠ v}).Connected) →
      G.IsRegularOfDegree 3 →
      S ≤ G →
      (∀ v, S.degree v = 0 ∨ S.degree v = 2) →
      (G \ S).Connected →
      ∃ cover : List (Finset (Sym2 (Fin n))),
        IsCycleDoubleCover G cover ∧ ContainsCyclesOf G S cover := by
  sorry

/-- Deleting no edges leaves the graph unchanged. -/
@[category test, AMS 5]
theorem sdiff_bot {V : Type*} (G : SimpleGraph V) : G \ (⊥ : SimpleGraph V) = G := by
  simp

/-- A subgraph is contained in the original graph. -/
@[category test, AMS 5]
theorem subgraph_le_self {V : Type*} (G : SimpleGraph V) : G ≤ G :=
  le_rfl

/-- The empty edge set is not a cycle, because the empty graph is not connected unless... recorded as a degree condition. -/
@[category test, AMS 5]
theorem degree_bot {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    (⊥ : SimpleGraph V).degree v = 0 := by
  simp

end CycleDoubleCoverPredefined
