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
# Partitioning complete geometric graphs into plane subgraphs

A complete geometric graph is a finite set of points in the plane, with no three collinear,
together with the straight segments joining every pair.

Bose, Hurtado, Rivera-Campo and Wood asked whether there is a constant `c < 1` such that
every complete geometric graph on `n` points can be partitioned into at most `c * n` plane
subgraphs. Equivalently, the edges can be coloured with at most `c * n` colours so that
crossing edges receive different colours.

The lower bound `n / 2` comes from point sets with `n / 2` pairwise crossing edges.
The best general upper bound is `n - sqrt (n / 12)`. Dumitrescu and Pach proved the
conjecture for dense point sets, but the general case remains open.

*References:*
* P. Bose, F. Hurtado, E. Rivera-Campo and D. R. Wood, *Partitions of complete geometric graphs
  into plane trees*, Comput. Geom. 34 (2006), 116-125.
* A. Dumitrescu and J. Pach, *Partitioning Complete Geometric Graphs on Dense Point Sets into
  Plane Subgraphs*, arXiv:2405.17172.
* Open Problem Garden, *Edge-Colouring Geometric Complete Graphs*.
-/

@[expose] public section

namespace GeometricPlanePartition

abbrev Point := EuclideanSpace ℝ (Fin 2)

def orient (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- No three of the points are collinear, and the points are distinct. -/
def GeneralPosition {n : ℕ} (p : Fin n → Point) : Prop :=
  Function.Injective p ∧
    ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0

/-- An unordered edge, stored with increasing endpoints. -/
def Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

/-- Two edges properly cross when their open segments meet. Shared endpoints do not count. -/
def ProperCross {n : ℕ} (p : Fin n → Point) (e f : Edge n) : Prop :=
  e ≠ f ∧
    e.1.1 ≠ f.1.1 ∧ e.1.1 ≠ f.1.2 ∧ e.1.2 ≠ f.1.1 ∧ e.1.2 ≠ f.1.2 ∧
    (∃ x, x ∈ openSegment ℝ (p e.1.1) (p e.1.2) ∧
      x ∈ openSegment ℝ (p f.1.1) (p f.1.2))

/-- A colouring in which crossing edges receive different colours. -/
def PlaneColouring {n k : ℕ} (p : Fin n → Point) (col : Edge n → Fin k) : Prop :=
  ∀ e f, ProperCross p e f → col e ≠ col f

/-- The edges can be coloured with at most `k` colours so that no colour class contains a crossing. -/
def ColourableWith {n : ℕ} (p : Fin n → Point) (k : ℕ) : Prop :=
  ∃ col : Edge n → Fin k, PlaneColouring p col

/--
**Bose–Hurtado–Rivera-Campo–Wood conjecture.**

Is there a constant `c < 1` such that, for all sufficiently large `n`, every complete
geometric graph on `n` points in general position can be partitioned into at most `c * n`
plane subgraphs?
-/
@[category research open, question, AMS 5 52]
theorem geometric_plane_partition_conjecture :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ p : Fin n → Point, GeneralPosition p →
        ∃ k : ℕ, (k : ℝ) ≤ c * n ∧ ColourableWith p k := by
  sorry

/-- The orientation determinant is alternating in the last two arguments. -/
@[category test, AMS 5 52]
theorem orient_swap (a b c : Point) : orient a b c = - orient a c b := by
  simp [orient]
  ring

/-- A point has orientation zero with itself. -/
@[category test, AMS 5 52]
theorem orient_self (a b : Point) : orient a b b = 0 := by
  simp [orient]
  ring

/-- An edge is stored with its first endpoint strictly before its second. -/
@[category test, AMS 5 52]
theorem edge_lt {n : ℕ} (e : Edge n) : e.1.1 < e.1.2 :=
  e.2

/-- Proper crossings are symmetric. -/
@[category test, AMS 5 52]
theorem properCross_symm {n : ℕ} (p : Fin n → Point) {e f : Edge n}
    (h : ProperCross p e f) : ProperCross p f e := by
  rcases h with ⟨hne, h1, h2, h3, h4, x, hx1, hx2⟩
  exact ⟨hne.symm, h1.symm, h3.symm, h2.symm, h4.symm, x, hx2, hx1⟩

end GeometricPlanePartition
