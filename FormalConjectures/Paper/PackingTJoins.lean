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
# Packing T-joins

by Matt DeVos

There exists a fixed constant `c` so that every graft with minimum `T`-cut size at least `k` contains a `T`-join packing of size at least `(2/3)k - c`.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/packing_t_joins)
-/

@[expose] public section

open SimpleGraph

namespace PackingTJoins

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges of `G` with exactly one end in `X`. -/
def cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∃ x ∈ X, ∃ y ∉ X, e = s(x, y)

/-- A `T`-cut is a cut `δ(X)` with `|X ∩ T|` odd. -/
def IsTCut (G : SimpleGraph V) [DecidableRel G.Adj] (T X : Finset V) : Prop :=
  Odd (X ∩ T).card ∧ X.Nonempty ∧ X ≠ Finset.univ

/-- `S` is a `T`-join: the vertices of odd degree in the spanning subgraph with edge set `S` are exactly `T`. -/
def IsTJoin (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (S : Finset (Sym2 V)) : Prop :=
  S ⊆ G.edgeFinset ∧
    ∀ v : V, Odd ((S.filter fun e => v ∈ e).card) ↔ v ∈ T

/-- The minimum size of a `T`-cut, or `0` if there is none. -/
noncomputable def minTCut (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : ℕ :=
  sInf {n : ℕ | ∃ X : Finset V, IsTCut G T X ∧ (cutEdges G X).card = n}

/-- There is a packing of `m` pairwise disjoint `T`-joins. -/
def HasTJoinPacking (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (m : ℕ) : Prop :=
  ∃ P : Finset (Finset (Sym2 V)), P.card = m ∧
    (∀ S ∈ P, IsTJoin G T S) ∧
    ∀ S ∈ P, ∀ R ∈ P, S ≠ R → Disjoint S R

/--
**Packing T-joins.**

There is a fixed constant `c` such that every finite graft `(G, T)`, with `T` of even cardinality, whose minimum `T`-cut has size at least `k`, contains at least `(2/3)k - c` pairwise disjoint `T`-joins.
-/
@[category research open, AMS 5]
theorem packing_t_joins :
    ∃ c : ℝ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (T : Finset V) (k : ℕ),
        Even T.card → k ≤ minTCut G T →
          ∃ m : ℕ, HasTJoinPacking G T m ∧ ((2 : ℝ) / 3) * k - c ≤ m := by
  sorry

/-- The empty collection is a packing of size 0. -/
@[category test, AMS 5]
theorem empty_packing (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    HasTJoinPacking G T 0 := by
  refine ⟨∅, rfl, ?_, ?_⟩
  · intro S hS
    simp at hS
  · intro S hS
    simp at hS

/-- The empty edge set is a `T`-join for `T = ∅` exactly when every degree is even, which holds for the empty edge set. -/
@[category test, AMS 5]
theorem empty_is_tjoin_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTJoin G ∅ ∅ := by
  constructor
  · exact Finset.empty_subset _
  · intro v
    simp

/-- A cut edge set is a subset of the edge set. -/
@[category test, AMS 5]
theorem cutEdges_subset (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    cutEdges G X ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

end PackingTJoins
