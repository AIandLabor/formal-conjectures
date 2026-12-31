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
# Reflexivity of point sets

A polygonization of a finite point set is a simple polygon whose vertices are exactly those points.
The reflexivity of a point set is the smallest number of reflex vertices in any of its polygonizations.
Let `ρ(n)` be the maximum of this number over all sets of `n` points.

Arkin, Fekete, Hurtado, Mitchell, Noy, Sacristán and Sethia proved
`⌊n / 4⌋ ≤ ρ(n)` and conjectured equality. The best recorded upper bound is `(5 / 12) n + O(1)`.

*References:*
* E. M. Arkin, S. P. Fekete, F. Hurtado, J. S. B. Mitchell, M. Noy, V. Sacristán and S. Sethia,
  *On the reflexivity of point sets*, arXiv:cs/0210003.
* TOPP, Problem 66, *Reflexivity of Point Sets*.
-/

@[expose] public section

namespace ReflexivityPointSets

abbrev Point := EuclideanSpace ℝ (Fin 2)

def orient (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Successor along the cyclic order given by `σ`. -/
def Next {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  σ (σ.symm i + 1)

/-- Two edges are adjacent along the cycle when they share a vertex of the cycle. -/
def AdjacentEdges {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  i = j ∨ Next σ i = j ∨ Next σ j = i

/-- A simple polygonization: distinct points, and nonadjacent edges are disjoint. -/
def SimplePolygonization {n : ℕ} [NeZero n] (p : Fin n → Point) (σ : Equiv.Perm (Fin n)) : Prop :=
  Function.Injective p ∧ 3 ≤ n ∧
    ∀ i j : Fin n, ¬ AdjacentEdges σ i j →
      Disjoint (segment ℝ (p i) (p (Next σ i))) (segment ℝ (p j) (p (Next σ j)))

/-- Signed area, used to determine the orientation of the polygon. -/
noncomputable def signedArea {n : ℕ} [NeZero n] (p : Fin n → Point) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, orient 0 (p i) (p (Next σ i))

/-- A vertex is reflex when its turn disagrees with the orientation of the polygon. -/
def IsReflex {n : ℕ} [NeZero n] (p : Fin n → Point) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  let prev := σ (σ.symm i + (-1))
  if 0 < signedArea p σ then orient (p prev) (p i) (p (Next σ i)) < 0
  else orient (p prev) (p i) (p (Next σ i)) > 0

noncomputable def reflexCount {n : ℕ} [NeZero n] (p : Fin n → Point) (σ : Equiv.Perm (Fin n)) : ℕ :=
  {i : Fin n | IsReflex p σ i}.ncard

/-- The reflexivity of a point set: the least number of reflex vertices in a simple polygonization. -/
noncomputable def reflexivity {n : ℕ} [NeZero n] (p : Fin n → Point) : ℕ :=
  sInf {k | ∃ σ : Equiv.Perm (Fin n), SimplePolygonization p σ ∧ reflexCount p σ = k}

/--
**Reflexivity conjecture.**

Is `ρ(n) = ⌊n / 4⌋`? That is, does every set of `n` points that admits a simple polygonization have a polygonization with at most
`⌊n / 4⌋` reflex vertices, while some set needs that many?
-/
@[category research open, question, AMS 52]
theorem reflexivity_conjecture :
    ∀ (n : ℕ) [NeZero n], 3 ≤ n →
      (∀ p : Fin n → Point, Function.Injective p →
        (∃ σ : Equiv.Perm (Fin n), SimplePolygonization p σ) →
        ∃ σ : Equiv.Perm (Fin n), SimplePolygonization p σ ∧ reflexCount p σ ≤ n / 4) ∧
      ∃ p : Fin n → Point, Function.Injective p ∧ reflexivity p = n / 4 := by
  sorry

/-- The orientation determinant vanishes on repeated points. -/
@[category test, AMS 52]
theorem orient_self (a b : Point) : orient a b b = 0 := by
  simp [orient]
  ring

/-- An edge is adjacent to itself. -/
@[category test, AMS 52]
theorem adjacentEdges_self {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    AdjacentEdges σ i i :=
  Or.inl rfl

/-- The successor map is the next vertex in the cyclic order. -/
@[category test, AMS 52]
theorem next_apply {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Next σ (σ i) = σ (i + 1) := by
  simp [Next]

/-- A simple polygonization has at least three vertices. -/
@[category test, AMS 52]
theorem simple_three {n : ℕ} [NeZero n] {p : Fin n → Point} {σ : Equiv.Perm (Fin n)}
    (h : SimplePolygonization p σ) : 3 ≤ n :=
  h.2.1

end ReflexivityPointSets
