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
# Kourovka Notebook Problem 19.19

by P. J. Cameron

A finite transitive permutation group `G` has the road closure property if, given any orbit `O` of `G` on 2-sets, and any proper block of imprimitivity for `G` acting on `O`, the graph with edge set `O \ B` is connected.

Classify the basic primitive groups `G` which do not have the road closure property. In particular, is it true that such a group either has a subgroup of index at most 3 or is almost simple?

*Reference:* [Kourovka Notebook](https://kourovka-notebook.org/), Problem 19.19
-/

@[expose] public section

open MulAction

namespace Kourovka.«19_19»

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- Unordered pairs of distinct points. -/
def TwoSet (Ω : Type*) := { s : Finset Ω // s.card = 2 }

/-- The induced action on 2-sets. -/
noncomputable instance [DecidableEq Ω] : MulAction G (TwoSet Ω) where
  smul g s := ⟨s.1.image (fun x => g • x), by
    classical
    rw [Finset.card_image_of_injective _ (MulAction.injective g)]
    exact s.2⟩
  one_smul s := by
    apply Subtype.ext
    change s.1.image (fun x => (1 : G) • x) = s.1
    ext x
    simp
  mul_smul g h s := by
    apply Subtype.ext
    change s.1.image (fun x => (g * h) • x) = (s.1.image (fun x => h • x)).image (fun x => g • x)
    ext x
    simp [Finset.mem_image, mul_smul]

/-- An orbit of `G` on 2-sets. -/
def IsOrbitOnTwoSets [DecidableEq Ω] (O : Set (TwoSet Ω)) : Prop :=
  ∃ s ∈ O, O = MulAction.orbit G s

/-- A block of imprimitivity for the action of `G` on a set of 2-sets. -/
def IsBlock [DecidableEq Ω] (B : Set (TwoSet Ω)) : Prop :=
  B.Nonempty ∧ ∀ g : G,
    ((fun s => g • s) '' B = B) ∨ Disjoint ((fun s => g • s) '' B) B

/-- The graph on `Ω` whose edges are the 2-sets in `E`. -/
def graphOfEdges (E : Set (TwoSet Ω)) : SimpleGraph Ω where
  Adj x y := x ≠ y ∧ ∃ s : TwoSet Ω, s ∈ E ∧ (x ∈ s.1 ∧ y ∈ s.1)
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, by
      obtain ⟨s, hs, hx, hy⟩ := h.2
      exact ⟨s, hs, hy, hx⟩⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

/-- The road closure property. -/
def HasRoadClosure [DecidableEq Ω] : Prop :=
  ∀ O : Set (TwoSet Ω), IsOrbitOnTwoSets (G := G) O →
    ∀ B : Set (TwoSet Ω), B ⊆ O → B ⊂ O → IsBlock (G := G) B →
      (graphOfEdges (O \ B)).Connected

/-- `G` is almost simple: it has a nonabelian simple normal subgroup whose centralizer is trivial. -/
def IsAlmostSimple (G : Type*) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
    Subgroup.centralizer (N : Set G) = ⊥

/-- A primitive group is basic if it is not permutation-isomorphic to a subgroup of a wreath product in its product action, with more than one factor. Encoded by the absence of a nontrivial product decomposition preserved by the action. -/
def IsBasic [Fintype Ω] [DecidableEq Ω] : Prop :=
  IsPreprimitive G Ω ∧
    ¬ ∃ (Δ : Type) (_ : Fintype Δ) (_ : DecidableEq Δ) (k : ℕ),
      2 ≤ k ∧ 2 ≤ Fintype.card Δ ∧
      ∃ e : Ω ≃ (Fin k → Δ),
        ∀ g : G, ∃ σ : Equiv.Perm (Fin k), ∃ τ : Fin k → Equiv.Perm Δ,
          ∀ x : Ω, ∀ i : Fin k, e (g • x) (σ i) = τ i (e x i)

/--
**Kourovka Notebook Problem 19.19.**

If `G` is a finite basic primitive permutation group without the road closure property, then either `G` has a subgroup of index at most `3`, or `G` is almost simple.
-/ 
@[category research open, AMS 20]
theorem kourovka_19_19 :
    ∀ (G Ω : Type) [Group G] [Fintype G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω],
      IsBasic (G := G) (Ω := Ω) →
      ¬ HasRoadClosure (G := G) (Ω := Ω) →
        (∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ 3) ∨ IsAlmostSimple G := by
  sorry

/-- The trivial subgroup has index equal to the group order. -/
@[category test, AMS 20]
theorem bot_index : (⊥ : Subgroup (Equiv.Perm (Fin 3))).index = Fintype.card (Equiv.Perm (Fin 3)) := by
  simp [Subgroup.index_bot]

/-- A two-element finset has cardinality 2. -/
@[category test, AMS 20]
theorem pair_card : ({0, 1} : Finset (Fin 3)).card = 2 := by
  decide

/-- Index at most 3 includes index 1. -/
@[category test, AMS 20]
theorem index_one_le_three : (1 : ℕ) ≤ 3 := by
  decide

end Kourovka.«19_19»
