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
# On-line Ohba's conjecture

The *on-line choice number* (or *paintability*) $\mathrm{ch}^{\mathrm{OL}}(G)$ of a finite graph
$G$ was introduced independently by Schauz [Sch09] and Zhu [Zhu09] via a two-player game between
Lister and Painter. Starting with all vertices uncoloured and each vertex given a budget of $k$
colours, at each round Lister chooses a non-empty subset $S$ of uncoloured vertices and Painter
colours an independent subset $I \subseteq S$ with the current colour while reducing the remaining
budget of every vertex in $S$ by $1$. Painter wins if every vertex is coloured before any
uncoloured vertex runs out of budget.

Huang, Wong and Zhu [HWZ12] conjectured an on-line analogue of Ohba's conjecture: if
$|V(G)| \le 2\chi(G)$, then $\mathrm{ch}^{\mathrm{OL}}(G) = \chi(G)$.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/on_line_ohbas_conjecture)
* [HWZ12] Huang, P.-Y., Wong, T.-L., Zhu, X. (2012). "Application of polynomial method to on-line
  colouring of graphs." *European J. Combin.* 33, pp. 872--883.
* [Sch09] Schauz, U. (2009). "Mr. Paint and Mrs. Correct." *Electron. J. Combin.* 16(1), R77.
* [Zhu09] Zhu, X. (2009). "On-line list colouring of graphs." *Electron. J. Combin.* 16(1), R127.
-/

@[expose] public section

open SimpleGraph

namespace OnLineOhbaConjecture

variable {V : Type*} [DecidableEq V]

/-- Reducing the budget on a non-empty subset `S ⊆ U` (and removing any `I`) strictly decreases
the total remaining budget on `U`. -/
@[category API, AMS 5]
lemma sum_budget_lt {U S I : Finset V} {f : V → ℕ}
    (hf : ∀ v ∈ U, 0 < f v) (hS : S.Nonempty) (hSU : S ⊆ U) :
    ∑ v ∈ U \ I, (if v ∈ S then f v - 1 else f v) < ∑ v ∈ U, f v := by
  have hle : ∑ v ∈ U \ I, (if v ∈ S then f v - 1 else f v) ≤ ∑ v ∈ U \ I, f v :=
    Finset.sum_le_sum fun v _ ↦ by split_ifs <;> omega
  rcases hS with ⟨w, hwS⟩
  have hwU : w ∈ U := hSU hwS
  by_cases hwI : w ∈ I
  · have hsub : U \ I ⊆ U.erase w := fun v hv ↦ by
      rw [Finset.mem_sdiff] at hv
      exact Finset.mem_erase.mpr ⟨fun h ↦ hv.2 (h ▸ hwI), hv.1⟩
    calc ∑ v ∈ U \ I, (if v ∈ S then f v - 1 else f v)
        ≤ ∑ v ∈ U \ I, f v := hle
      _ ≤ ∑ v ∈ U.erase w, f v := Finset.sum_le_sum_of_subset hsub
      _ < ∑ v ∈ U, f v := by
        rw [← Finset.add_sum_erase U f hwU]
        exact Nat.lt_add_of_pos_left (hf w hwU)
  · have hw_mem : w ∈ U \ I := Finset.mem_sdiff.mpr ⟨hwU, hwI⟩
    have hlt : ∑ v ∈ U \ I, (if v ∈ S then f v - 1 else f v) < ∑ v ∈ U \ I, f v := by
      refine Finset.sum_lt_sum (fun v _ ↦ by split_ifs <;> omega) ⟨w, hw_mem, ?_⟩
      simp only [hwS, ↓reduceIte]
      exact Nat.sub_lt (hf w hwU) Nat.zero_lt_one
    exact lt_of_lt_of_le hlt (Finset.sum_le_sum_of_subset Finset.sdiff_subset)

/-- Painter has a winning strategy in the on-line list colouring (painting) game on the uncoloured
vertex set `U` with remaining list-size budget `f : V → ℕ`. -/
def IsPaintable (G : SimpleGraph V) (U : Finset V) (f : V → ℕ) : Prop :=
  U = ∅ ∨
  ∃ (_hf : ∀ v ∈ U, 0 < f v),
    ∀ S : Finset V, S.Nonempty → S ⊆ U →
      ∃ I : Finset V, I ⊆ S ∧ G.IsIndepSet (I : Set V) ∧
        IsPaintable G (U \ I) (fun v ↦ if v ∈ S then f v - 1 else f v)
termination_by ∑ v ∈ U, f v
decreasing_by
  exact sum_budget_lt _hf ‹_› ‹_›

/-- A finite graph `G` is **`k`-paintable** (or **`k`-on-line choosable**) if Painter has a
winning strategy when every vertex starts with budget `k`. -/
def Paintable [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsPaintable G Finset.univ (fun _ ↦ k)

/-- The **on-line choice number** (paintability) of a finite graph `G`: the least `k` for which
`G` is `k`-paintable. -/
noncomputable def onLineChoiceNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | Paintable G k}

/-- A single-vertex graph is `1`-paintable. -/
@[category test, AMS 5]
theorem paintable_unit_one : Paintable (⊥ : SimpleGraph Unit) 1 := by
  unfold Paintable
  rw [IsPaintable]
  right
  refine ⟨fun _ _ ↦ Nat.zero_lt_one, fun S hS _ ↦ ?_⟩
  refine ⟨S, Finset.Subset.refl S, ?_, ?_⟩
  · intro u _ v _ huv
    exact absurd (Subsingleton.elim u v) huv
  · have hSu : S = Finset.univ := Finset.eq_univ_of_forall fun u ↦ by
      rcases hS with ⟨w, hw⟩
      rwa [Subsingleton.elim u w]
    rw [hSu, Finset.sdiff_self, IsPaintable]
    left
    rfl

/-- A single-vertex graph is not `0`-paintable. -/
@[category test, AMS 5]
theorem not_paintable_unit_zero : ¬ Paintable (⊥ : SimpleGraph Unit) 0 := by
  unfold Paintable
  rw [IsPaintable]
  rintro (h | ⟨hf, _⟩)
  · exact Finset.univ_nonempty.ne_empty h
  · exact Nat.lt_irrefl 0 (hf () (Finset.mem_univ ()))

/--
**On-Line Ohba's Conjecture (Huang, Wong and Zhu 2012).**

For every finite graph $G$ with $|V(G)| \le 2\chi(G)$, the on-line choice number of $G$ equals
its chromatic number $\chi(G)$.
-/
@[category research open, AMS 5]
theorem on_line_ohba_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (Fintype.card V : ℕ∞) ≤ 2 * G.chromaticNumber →
      onLineChoiceNumber G = G.chromaticNumber.toNat := by
  sorry

end OnLineOhbaConjecture
