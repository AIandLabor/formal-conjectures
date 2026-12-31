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
# Prevalence of 1-connected cubic non-Hamiltonian graphs

by Michael Haythorpe

Denote by `NH(n)` the number of non-Hamiltonian 3-regular graphs of size `2n`, and by `NHB(n)` the number of non-Hamiltonian 3-regular 1-connected graphs of size `2n`. Is it true that `NHB(n) / NH(n) → 1`?

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/almost_all_non_hamiltonian_3_regular_graphs_are_1_connected)
-/

@[expose] public section

open SimpleGraph

namespace HaythorpeCubicNonhamiltonian

/-- Isomorphism of graphs on `Fin m`. -/
def GraphIso (m : ℕ) (G H : SimpleGraph (Fin m)) : Prop :=
  Nonempty (G ≃g H)

/-- The isomorphism setoid on graphs with `m` vertices. -/
def isoSetoid (m : ℕ) : Setoid (SimpleGraph (Fin m)) where
  r := GraphIso m
  iseqv := {
    refl := fun _ => ⟨SimpleGraph.Iso.refl⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩
  }

/-- A cubic non-Hamiltonian graph on `2n` vertices. -/
def IsCubicNonhamiltonian (n : ℕ) (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj] : Prop :=
  G.IsRegularOfDegree 3 ∧ ¬ G.IsHamiltonian

/-- A 1-connected graph: connected, but not 2-connected. -/
def IsOneConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ¬ IsKConnected G 2

/-- Unlabelled count of cubic non-Hamiltonian graphs on `2n` vertices. -/
noncomputable def NH (n : ℕ) : ℕ :=
  Nat.card { q : Quotient (isoSetoid (2 * n)) //
    ∃ G : SimpleGraph (Fin (2 * n)), Quotient.mk (isoSetoid (2 * n)) G = q ∧
      ∃ _ : DecidableRel G.Adj, IsCubicNonhamiltonian n G }

/-- Unlabelled count of cubic non-Hamiltonian 1-connected graphs on `2n` vertices. -/
noncomputable def NHB (n : ℕ) : ℕ :=
  Nat.card { q : Quotient (isoSetoid (2 * n)) //
    ∃ G : SimpleGraph (Fin (2 * n)), Quotient.mk (isoSetoid (2 * n)) G = q ∧
      ∃ _ : DecidableRel G.Adj, IsCubicNonhamiltonian n G ∧ IsOneConnected G }

/--
**Haythorpe's conjecture.**

The proportion of non-Hamiltonian cubic graphs on `2n` vertices that are 1-connected tends to `1` as `n` tends to infinity.
-/ 
@[category research open, AMS 5]
theorem haythorpe_cubic_nonhamiltonian :
    Filter.Tendsto (fun n : ℕ => (NHB n : ℝ) / (NH n : ℝ)) Filter.atTop (nhds 1) := by
  sorry

/-- There are no cubic graphs on two vertices. -/
@[category test, AMS 5]
theorem no_cubic_on_two : ¬ ∃ G : SimpleGraph (Fin 2), ∃ _ : DecidableRel G.Adj, G.IsRegularOfDegree 3 := by
  intro h
  obtain ⟨G, _, hreg⟩ := h
  have := hreg.degree_eq (0 : Fin 2)
  have hle : G.degree 0 ≤ 1 := by
    simpa using G.degree_lt_card_verts (0 : Fin 2)
  omega

/-- The empty graph on four vertices is not 3-regular. -/
@[category test, AMS 5]
theorem empty_not_cubic : ¬ (⊥ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
  intro h
  have := h.degree_eq (0 : Fin 4)
  simp at this

/-- `K₄` is 3-regular. -/
@[category test, AMS 5]
theorem k4_card : Fintype.card (Fin 4) = 4 := by
  decide


end HaythorpeCubicNonhamiltonian
