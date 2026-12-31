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
# Arc-disjoint strongly connected spanning subdigraphs

Bang-Jensen and Yeo asked whether there is an integer $k$ such that every
$k$-arc-connected digraph contains two arc-disjoint strongly connected spanning
subdigraphs.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/arc_disjoint_strongly_connected_spanning_subdigraphs)
-/

@[expose] public section

namespace ArcDisjointStrongSpanningSubdigraphs

/-- A directed walk in `D`, recorded as a nonempty list of vertices with consecutive arcs. -/
def IsWalk {V : Type*} (D : Digraph V) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => D.Adj u v ∧ IsWalk D (v :: rest)

/-- `u` can reach `v` by a directed walk. -/
def Reaches {V : Type*} (D : Digraph V) (u v : V) : Prop :=
  ∃ w : List V, IsWalk D w ∧ w.head? = some u ∧ w.getLast? = some v

/-- A digraph is strongly connected when every vertex reaches every vertex. -/
def StronglyConnected {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v : V, Reaches D u v

/-- Delete a set of arcs. -/
def deleteArcs {V : Type*} (D : Digraph V) (A : Set (V × V)) : Digraph V where
  Adj u v := D.Adj u v ∧ (u, v) ∉ A

/-- `D` is `k`-arc-connected if deleting fewer than `k` arcs leaves it strongly connected. -/
def IsKArcConnected {V : Type*} [Fintype V] (D : Digraph V) (k : ℕ) : Prop :=
  ∀ A : Finset (V × V), A.card < k → StronglyConnected (deleteArcs D (A : Set (V × V)))

/-- Two spanning subdigraphs are arc-disjoint. -/
def ArcDisjoint {V : Type*} (H₁ H₂ : Digraph V) : Prop :=
  ∀ u v, ¬ (H₁.Adj u v ∧ H₂.Adj u v)

/--
**Arc-disjoint strongly connected spanning subdigraphs.**

Does there exist an integer $k$ such that every finite $k$-arc-connected digraph
contains two arc-disjoint strongly connected spanning subdigraphs?
-/
@[category research open, question, AMS 5]
theorem arc_disjoint_strongly_connected_spanning_subdigraphs :
    ∃ k : ℕ, ∀ (V : Type) (_ : Fintype V) (D : Digraph V),
      IsKArcConnected D k →
        ∃ H₁ H₂ : Digraph V,
          H₁ ≤ D ∧ H₂ ≤ D ∧ ArcDisjoint H₁ H₂ ∧
            StronglyConnected H₁ ∧ StronglyConnected H₂ := by
  sorry

/-- A one-vertex list is a walk. -/
@[category test, AMS 5]
theorem singleton_walk {V : Type*} (D : Digraph V) (v : V) : IsWalk D [v] := trivial

/-- Every vertex reaches itself. -/
@[category test, AMS 5]
theorem reaches_self {V : Type*} (D : Digraph V) (v : V) : Reaches D v v :=
  ⟨[v], trivial, rfl, rfl⟩

/-- The complete digraph on one vertex is strongly connected. -/
@[category test, AMS 5]
theorem stronglyConnected_fin_one (D : Digraph (Fin 1)) : StronglyConnected D := by
  intro u v
  have : u = v := Subsingleton.elim _ _
  subst this
  exact reaches_self D u

end ArcDisjointStrongSpanningSubdigraphs
