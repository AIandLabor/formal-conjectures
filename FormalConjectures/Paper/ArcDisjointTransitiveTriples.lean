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
# Arc-disjoint transitive triples in tournaments

Let $f(n)$ be the minimum, over all tournaments of order $n$, of the maximum
number of arc-disjoint transitive subtournaments of order $3$. The conjecture
is $f(n) = \\lceil n(n-1)/6 - n/3 \\rceil$.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament).
-/

@[expose] public section

open Digraph

namespace ArcDisjointTransitiveTriples

/-- Three vertices form a transitive triple if one of them beats the other two and those two are ordered. -/
def IsTransitiveTriple {V : Type*} (G : Digraph V) (s : Finset V) : Prop :=
  s.card = 3 ∧ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s,
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj a c

/-- Two triples are arc-disjoint when they share at most one vertex. -/
def ArcDisjoint {V : Type*} [DecidableEq V] (s t : Finset V) : Prop :=
  (s ∩ t).card ≤ 1

/-- A packing is a finite set of pairwise arc-disjoint transitive triples. -/
def IsPacking {V : Type*} [DecidableEq V] (G : Digraph V) (P : Finset (Finset V)) : Prop :=
  (∀ s ∈ P, IsTransitiveTriple G s) ∧
    ∀ s ∈ P, ∀ t ∈ P, s ≠ t → ArcDisjoint s t

/-- The conjectured minimum $\\lceil n(n-3)/6 \\rceil$, as a natural number. -/
def conjecturedMinimum (n : ℕ) : ℕ :=
  if n < 3 then 0 else (n * (n - 3) + 5) / 6

/--
**Transitive-triple packing conjecture.**

Every tournament of order $n$ contains at least
$\\lceil n(n-1)/6 - n/3 \\rceil$ arc-disjoint transitive subtournaments of order $3$.
-/
@[category research open, AMS 5]
theorem transitive_triple_packing :
    ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTournament →
        ∃ P : Finset (Finset V), IsPacking G P ∧ conjecturedMinimum n ≤ P.card := by
  sorry

/-- The empty collection is a packing. -/
@[category test, AMS 5]
theorem empty_packing {V : Type*} [DecidableEq V] (G : Digraph V) :
    IsPacking G (∅ : Finset (Finset V)) := by
  simp [IsPacking]

/-- The conjectured minimum is zero below order three. -/
@[category test, AMS 5]
theorem conjecturedMinimum_small (n : ℕ) (hn : n < 3) : conjecturedMinimum n = 0 := by
  simp [conjecturedMinimum, hn]

/-- For $n = 3$ the conjectured minimum is zero. -/
@[category test, AMS 5]
theorem conjecturedMinimum_three : conjecturedMinimum 3 = 0 := by
  decide

/-- For $n = 6$ the conjectured minimum is three. -/
@[category test, AMS 5]
theorem conjecturedMinimum_six : conjecturedMinimum 6 = 3 := by
  decide

end ArcDisjointTransitiveTriples
