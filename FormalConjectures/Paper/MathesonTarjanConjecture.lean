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
# The Matheson–Tarjan conjecture

Matheson and Tarjan conjectured that every sufficiently large plane triangulation has a
dominating set of size at most one quarter of its vertices.

A finite simple graph is planar if and only if it has a straight-line planar drawing, by
Fáry's theorem. A plane triangulation on at least three vertices is a maximal planar graph:
it is planar, and adding any missing edge destroys planarity.

The conjecture remains open. Small triangulations can need more than one quarter of their
vertices, which is why the statement asks only for sufficiently large order.

*References:*
* L. R. Matheson and R. E. Tarjan, *Dominating sets in planar graphs*, European J. Combin. 17 (1996), 565–568.
* K. Enami, N. Matsumoto and T. Yashima, *Contributions to conjectures on planar graphs: Induced Subgraphs, Treewidth, and Dominating Sets*, arXiv:2506.10471.
* Open Problem Garden, *Domination in plane triangulations*.
-/

@[expose] public section

open SimpleGraph

namespace MathesonTarjan

/-- A straight-line planar drawing of a graph on `Fin n`: distinct points in the plane, such that
no edge passes through a vertex other than its endpoints, and two distinct edges meet only at a
common endpoint. By Fáry's theorem, a finite simple graph is planar if and only if it has such a
drawing. -/
def HasPlanarDrawing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
    (∀ a b v, G.Adj a b → p v ∈ segment ℝ (p a) (p b) → v = a ∨ v = b) ∧
    (∀ a b c d, G.Adj a b → G.Adj c d → ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      ∀ x ∈ segment ℝ (p a) (p b), x ∈ segment ℝ (p c) (p d) →
        ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = p v)

/-- The graph obtained from `G` by adding the edge between `u` and `v`. -/
def addEdge {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- A maximal planar graph on at least three vertices: it has a straight-line planar drawing,
and it is not a proper spanning subgraph of another planar graph on the same vertices.
For `n ≥ 3` these are exactly the plane triangulations. -/
def IsMaximalPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  3 ≤ n ∧ HasPlanarDrawing G ∧
    ∀ u v : Fin n, u ≠ v → ¬ G.Adj u v → ¬ HasPlanarDrawing (addEdge G u v)

/--
**Matheson–Tarjan conjecture.**

Is there a bound `N` such that every plane triangulation on `n ≥ N` vertices has a dominating
set of size at most `n / 4`?
-/
@[category research open, question, AMS 5]
theorem matheson_tarjan_conjecture :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
      IsMaximalPlanar G → 4 * G.dominationNumber ≤ n := by
  sorry

/-- The whole vertex set dominates the graph. -/
@[category test, AMS 5]
theorem univ_isDominating {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.IsDominating (Set.univ : Set (Fin n)) := by
  intro v
  exact Or.inl (Set.mem_univ v)

/-- The domination number is at most the number of vertices. -/
@[category test, AMS 5]
theorem dominationNumber_le_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.dominationNumber ≤ n := by
  have h := SimpleGraph.dominationNumber_le_of_isDominating G (Finset.univ : Finset (Fin n))
    (by
      intro v
      exact Or.inl (Finset.mem_univ v))
  simpa using h

/-- Adding an edge makes its endpoints adjacent, when they are distinct. -/
@[category test, AMS 5]
theorem addEdge_adj {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (h : u ≠ v) :
    (addEdge G u v).Adj u v := by
  rw [addEdge, SimpleGraph.sup_adj]
  right
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨by simp, h⟩

/-- A maximal planar graph has a straight-line planar drawing. -/
@[category test, AMS 5]
theorem maximalPlanar_hasPlanarDrawing {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsMaximalPlanar G) : HasPlanarDrawing G :=
  h.2.1

end MathesonTarjan
