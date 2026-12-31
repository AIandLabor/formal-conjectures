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
# Good edge labelings

by Julio Araujo, Nathann Cohen, Frederic Giroire and Frederic Havet

A good edge labeling assigns distinct numbers to the edges so that, between any two vertices,
there is at most one increasing path. A graph is critical if it has no good edge labeling but
every proper subgraph does. For every bound d, only finitely many critical graphs have average
degree less than d.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/good_edge_labelings)
-/

@[expose] public section

open SimpleGraph

namespace GoodEdgeLabelings

/-- A walk is increasing for an edge labeling if the labels strictly increase along the walk. -/
def IsIncreasing {V : Type*} (G : SimpleGraph V) (label : Sym2 V -> Real)
    {u v : V} (w : G.Walk u v) : Prop :=
  List.IsChain (fun e f => label e < label f) w.edges

/-- A good edge labeling uses distinct labels and has at most one increasing path
between any two distinct vertices. -/
def IsGoodLabeling {V : Type*} (G : SimpleGraph V) (label : Sym2 V -> Real) : Prop :=
  Set.InjOn label G.edgeSet ∧
    forall u v : V, u ≠ v ->
      forall w1 w2 : G.Walk u v,
        w1.IsPath -> w2.IsPath -> IsIncreasing G label w1 -> IsIncreasing G label w2 -> w1 = w2

/-- `G` has a good edge labeling. -/
def HasGoodLabeling {V : Type*} (G : SimpleGraph V) : Prop :=
  exists label : Sym2 V -> Real, IsGoodLabeling G label

/-- Critical: no good labeling, but every proper subgraph has one. -/
def IsCritical {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ HasGoodLabeling G ∧
    forall H : G.Subgraph, H ≠ ⊤ -> HasGoodLabeling H.coe

/--
**Good edge labelings.**

For every `d`, only finitely many good-edge-labeling critical graphs have average degree less than `d`.
Equivalently, their orders are bounded.
-/
@[category research open, AMS 5]
theorem good_edge_labelings :
    forall d : Real, exists N : Nat,
      forall (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsCritical G ->
          (2 * G.edgeFinset.card : Real) < d * Fintype.card V ->
            Fintype.card V <= N := by
  sorry

/-- The empty labeling on a graph with no edges is injective. -/
@[category test, AMS 5]
theorem injective_of_no_edges {V : Type*} (G : SimpleGraph V) (h : G.edgeSet = ∅)
    (label : Sym2 V -> Real) : Set.InjOn label G.edgeSet := by
  intro a ha b hb _
  have : a ∈ (∅ : Set (Sym2 V)) := h ▸ ha
  exact (Set.notMem_empty _ this).elim

/-- A graph with no edges has a good edge labeling. -/
@[category test, AMS 5]
theorem bot_has_good_labeling {V : Type*} : HasGoodLabeling (⊥ : SimpleGraph V) := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro a ha b hb _
    simp at ha
  · intro u v huv w1 w2 hw1 hw2 hi1 hi2
    cases w1 with
    | nil =>
      cases w2 with
      | nil => rfl
      | cons hadj _ => simp at hadj
    | cons hadj _ => simp at hadj

/-- Average degree of an edgeless graph is zero. -/
@[category test, AMS 5]
theorem bot_edge_card {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).edgeFinset.card = 0 := by
  simp

end GoodEdgeLabelings
