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
# Saturation of cycles in the hypercube

What is the saturation number of cycles of length $2\ell$ in the $d$-dimensional hypercube?

A spanning subgraph $F$ of $G$ is $(G,H)$-saturated if $F$ contains no copy of $H$,
but adding any missing edge of $G$ creates a copy of $H$.
$\operatorname{sat}(G,H)$ is the minimum number of edges in such a subgraph.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/saturation_in_the_hypercube), Saturation in the Hypercube.
-/

@[expose] public section

namespace SaturationInTheHypercube

/-- The $d$-dimensional hypercube: vertices are functions $\mathrm{Fin}\,d \to \mathrm{Bool}$,
adjacent when they differ in exactly one coordinate. -/
def hypercube (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := ∃! i : Fin d, x i ≠ y i
  symm := ⟨by
    intro x y h
    simpa [ne_comm] using h⟩
  loopless := ⟨by
    intro x h
    simp at h⟩

/-- $F$ is a spanning subgraph of $G$. -/
def IsSpanningSubgraph {V : Type*} (F G : SimpleGraph V) : Prop := F ≤ G

/-- $F$ contains a copy of the cycle $C_k$. -/
def ContainsCycle {V : Type*} (F : SimpleGraph V) (k : ℕ) [NeZero k] : Prop :=
  ∃ f : Fin k → V, Function.Injective f ∧
    (∀ i : Fin k, F.Adj (f i) (f (i + 1))) ∧ 3 ≤ k

/-- $F$ is $(G, C_k)$-saturated. -/
def Saturated {V : Type*} (G F : SimpleGraph V) (k : ℕ) [NeZero k] : Prop :=
  IsSpanningSubgraph F G ∧ ¬ ContainsCycle F k ∧
    ∀ ⦃x y : V⦄, G.Adj x y → ¬ F.Adj x y →
      ContainsCycle (F ⊔ SimpleGraph.fromEdgeSet {s(x, y)}) k

/-- The saturation number $\operatorname{sat}(Q_d, C_{2\ell})$. -/
noncomputable def sat (d ℓ : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : SimpleGraph (Fin d → Bool),
    (∃ _ : NeZero (2 * ℓ), Saturated (hypercube d) F (2 * ℓ)) ∧ F.edgeSet.ncard = m}

/-- The unknown saturation number. -/
noncomputable def saturation_in_the_hypercube.answer (d ℓ : ℕ) : ℕ := sorry

/--
**Saturation of cycles in the hypercube.**

Determine $\operatorname{sat}(Q_d, C_{2\ell})$.
-/
@[category research open, question value, AMS 5]
theorem saturation_in_the_hypercube (d ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hd : 2 * ℓ ≤ d) :
    sat d ℓ = saturation_in_the_hypercube.answer d ℓ := by
  sorry

@[category test, AMS 5]
theorem hypercube_loopless (d : ℕ) (x : Fin d → Bool) : ¬ (hypercube d).Adj x x := by
  simp [hypercube]

@[category test, AMS 5]
theorem bool_ne_symm (a b : Bool) : (a ≠ b) ↔ (b ≠ a) := ne_comm

@[category test, AMS 5]
theorem two_le_four : 2 ≤ 4 := by decide

end SaturationInTheHypercube
