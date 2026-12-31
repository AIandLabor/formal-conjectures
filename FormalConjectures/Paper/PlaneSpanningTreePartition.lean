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
# Partition of a complete geometric graph into plane spanning trees

For a set of points in the plane with no three collinear, the complete geometric graph
joins every pair by a straight segment.

The conjecture says that if the number of points is even, the edges can be partitioned
into plane spanning trees.

*References:*
* P. Bose, F. Hurtado, E. Rivera-Campo and D. R. Wood, *Partitions of complete geometric
  graphs into plane trees*, Comput. Geom. 34 (2006), 116-125.
* Open Problem Garden, *Partition of Complete Geometric Graph into Plane Trees*.
-/

@[expose] public section

namespace PlaneSpanningTreePartition

abbrev Point := EuclideanSpace ℝ (Fin 2)

def orient (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Distinct points, no three collinear. -/
def GeneralPosition {n : ℕ} (p : Fin n → Point) : Prop :=
  Function.Injective p ∧
    ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0

/-- An unordered edge, stored with increasing endpoints. -/
def Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

/-- Two edges properly cross when their open segments meet and they share no endpoint. -/
def ProperCross {n : ℕ} (p : Fin n → Point) (e f : Edge n) : Prop :=
  e ≠ f ∧
    e.1.1 ≠ f.1.1 ∧ e.1.1 ≠ f.1.2 ∧ e.1.2 ≠ f.1.1 ∧ e.1.2 ≠ f.1.2 ∧
    (∃ x, x ∈ openSegment ℝ (p e.1.1) (p e.1.2) ∧
      x ∈ openSegment ℝ (p f.1.1) (p f.1.2))

/-- The graph on the labelled vertices whose edges are the selected geometric edges. -/
def graphOf {n : ℕ} (E : Set (Edge n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {s | ∃ e ∈ E, s = s(e.1.1, e.1.2)}

/-- A plane spanning tree: a spanning tree whose edges do not properly cross. -/
def IsPlaneSpanningTree {n : ℕ} (p : Fin n → Point) (E : Set (Edge n)) : Prop :=
  (graphOf E).IsTree ∧
    ∀ e ∈ E, ∀ f ∈ E, ¬ ProperCross p e f

/-- The edges are partitioned into `k` plane spanning trees. -/
def HasPlaneSpanningTreePartition {n : ℕ} (p : Fin n → Point) (k : ℕ) : Prop :=
  ∃ part : Fin k → Set (Edge n),
    (∀ i, IsPlaneSpanningTree p (part i)) ∧
    (∀ e : Edge n, ∃! i, e ∈ part i)

/--
**Plane spanning tree partition conjecture.**

Does every complete geometric graph on an even number of points in general position
admit a partition of its edges into plane spanning trees?
-/
@[category research open, question, AMS 5 52]
theorem plane_spanning_tree_partition :
    ∀ m : ℕ, 1 ≤ m →
      ∀ p : Fin (2 * m) → Point, GeneralPosition p →
        HasPlaneSpanningTreePartition p m := by
  sorry

/-- The orientation determinant is alternating in the last two arguments. -/
@[category test, AMS 52]
theorem orient_swap (a b c : Point) : orient a b c = - orient a c b := by
  simp [orient]
  ring

/-- A point has orientation zero with itself. -/
@[category test, AMS 52]
theorem orient_self (a b : Point) : orient a b b = 0 := by
  simp [orient]
  ring

/-- An edge is stored with its first endpoint strictly before its second. -/
@[category test, AMS 5]
theorem edge_lt {n : ℕ} (e : Edge n) : e.1.1 < e.1.2 :=
  e.2

end PlaneSpanningTreePartition
