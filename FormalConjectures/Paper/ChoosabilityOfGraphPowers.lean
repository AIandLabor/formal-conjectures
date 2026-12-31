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
# Choosability of graph powers

Does there exist a positive constant `c` such that every graph `G` satisfies
`ch(G²) ≤ c χ(G²) log χ(G²)`?

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/choosability_of_graph_powers), Choosability of Graph Powers.
-/

@[expose] public section

namespace ChoosabilityOfGraphPowers

/-- The square of a graph joins distinct vertices at distance at most two. -/
def square {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v)
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h | ⟨w, hw⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨w, hw.2.symm, hw.1.symm⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

/-- A list assignment gives each vertex a finite set of colours. -/
abbrev Lists (V : Type*) := V → Finset ℕ

/-- `G` is colourable from the lists `L`. -/
def ListColourable {V : Type*} (G : SimpleGraph V) (L : Lists V) : Prop :=
  ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- `k` is an upper bound on the list chromatic number when every assignment of
lists of size `k` is colourable. -/
def Choosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : Lists V, (∀ v, (L v).card = k) → ListColourable G L

/-- The list chromatic number. -/
noncomputable def choiceNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | Choosable G k}

/--
**Choosability of graph powers.**

Is there a constant `c > 0` such that the choice number of the square of every finite
graph is at most `c` times `χ(G²) log χ(G²)`?
-/
@[category research open, question, AMS 5]
theorem choosability_of_graph_powers :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        2 ≤ (square G).chromaticNumber.toNat →
          (choiceNumber (square G) : ℝ) ≤
            c * (((square G).chromaticNumber.toNat) : ℝ) *
              Real.log (((square G).chromaticNumber.toNat) : ℝ) := by
  sorry

/-- The square has no loops. -/
@[category test, AMS 5]
theorem square_loopless {V : Type*} (G : SimpleGraph V) (u : V) :
    ¬ (square G).Adj u u := by
  intro h
  exact h.1 rfl

/-- Adjacency in `G` implies adjacency in the square. -/
@[category test, AMS 5]
theorem adj_square {V : Type*} (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    (square G).Adj u v :=
  ⟨h.ne, Or.inl h⟩

/-- A list of colours containing a colour contains that colour. -/
@[category test, AMS 5]
theorem mem_list_self (L : Finset ℕ) {a : ℕ} (h : a ∈ L) : a ∈ L := h

end ChoosabilityOfGraphPowers
