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
# Kourovka Problem 17.66

R. Guralnick asked whether there is a uniform bound on the dimension of the first
cohomology group `H^1(G, V)` as `G` ranges over finite groups and `V` ranges over
faithful absolutely irreducible modules for `G`.

*References:*
* R. Guralnick, The Kourovka Notebook, Problem 17.66.
*-/

@[expose] public section

namespace Kourovka.«17.66»

open scoped TensorProduct

/-- A linear action of `G` on `V`. -/
abbrev Action (k : Type*) (G : Type*) (V : Type*) [Field k] [Group G]
    [AddCommGroup V] [Module k V] := G →* (V ≃ₗ[k] V)

/-- The action is faithful when only the identity acts trivially. -/
def IsFaithful {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Action k G V) : Prop :=
  Function.Injective ρ

/-- A subspace is invariant when the action preserves it. -/
def IsInvariant {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Action k G V) (W : Submodule k V) : Prop :=
  ∀ g : G, ∀ v ∈ W, ρ g v ∈ W

/-- Irreducibility: the only invariant subspaces are zero and the whole space, and `V` is nonzero. -/
def IsIrreducibleAction {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Action k G V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule k V, IsInvariant ρ W → W = ⊥ ∨ W = ⊤

/-- The scalar extension of the action to the algebraic closure. -/
noncomputable def scalarExtension {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Action k G V) : Action (AlgebraicClosure k) G (AlgebraicClosure k ⊗[k] V) :=
  { toFun := fun g =>
      LinearEquiv.ofLinearMap
        (LinearMap.baseChange (AlgebraicClosure k) (ρ g).toLinearMap)
        (LinearMap.baseChange (AlgebraicClosure k) (ρ g).symm.toLinearMap)
        (by
          apply LinearMap.ext
          intro x
          induction x using TensorProduct.inductionOn with
          | tmul a v => simp
          | add x y hx hy => rw [map_add, hx, hy, map_add])
        (by
          apply LinearMap.ext
          intro x
          induction x using TensorProduct.inductionOn with
          | tmul a v => simp
          | add x y hx hy => rw [map_add, hx, hy, map_add])
    map_one' := by
      ext x
      induction x using TensorProduct.inductionOn with
      | tmul a v => simp
      | add x y hx hy => rw [map_add, hx, hy, map_add]
    map_mul' := by
      intro g h
      ext x
      induction x using TensorProduct.inductionOn with
      | tmul a v => simp [map_mul]
      | add x y hx hy => rw [map_add, hx, hy, map_add] }

/-- Absolute irreducibility: the action stays irreducible after extending scalars to an
algebraic closure. -/
def IsAbsolutelyIrreducible {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Action k G V) : Prop :=
  IsIrreducibleAction (scalarExtension ρ)

/-- A 1-cocycle. -/
def IsCocycle {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Action k G V) (f : G → V) : Prop :=
  ∀ g h : G, f (g * h) = f g + ρ g (f h)

/-- A 1-coboundary. -/
def IsCoboundary {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Action k G V) (f : G → V) : Prop :=
  ∃ v : V, ∀ g : G, f g = ρ g v - v

/-- The first cohomology, as cocycles modulo coboundaries, has dimension at most `d`.
This is expressed by saying that every set of `d + 1` cocycles is linearly dependent
modulo coboundaries. -/
def CohomologyDimLE {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Action k G V) (d : ℕ) : Prop :=
  ∀ f : Fin (d + 1) → G → V, (∀ i, IsCocycle ρ (f i)) →
    ∃ c : Fin (d + 1) → k, (∃ i, c i ≠ 0) ∧ IsCoboundary ρ (fun g => ∑ i, c i • f i g)

/-- The zero map is a cocycle. -/
@[category test, AMS 20]
theorem isCocycle_zero {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Action k G V) : IsCocycle ρ (fun _ => 0) := by
  intro g h
  simp

/-- The zero map is a coboundary. -/
@[category test, AMS 20]
theorem isCoboundary_zero {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Action k G V) : IsCoboundary ρ (fun _ => 0) := by
  refine ⟨0, ?_⟩
  intro g
  simp

/-- Every coboundary is a cocycle. -/
@[category test, AMS 20]
theorem isCocycle_of_isCoboundary {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Action k G V) {f : G → V} (hf : IsCoboundary ρ f) : IsCocycle ρ f := by
  obtain ⟨v, hv⟩ := hf
  intro g h
  simp [hv, map_mul]

/-- The zero subspace is invariant. -/
@[category test, AMS 20]
theorem isInvariant_bot {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Action k G V) : IsInvariant ρ (⊥ : Submodule k V) := by
  intro g v hv
  simp only [Submodule.mem_bot] at hv ⊢
  simp [hv]

/--
**Kourovka Problem 17.66.**

Is there a positive integer `d` such that `dim H^1(G, V) ≤ d` whenever `G` is finite and
`V` is a faithful absolutely irreducible module for `G`?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_66 :
    ∃ d : ℕ, 0 < d ∧
      ∀ (k : Type) [Field k] (G : Type) [Group G] [Finite G]
        (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        (ρ : Action k G V),
        IsFaithful ρ → IsAbsolutelyIrreducible ρ → CohomologyDimLE ρ d := by
  sorry

end Kourovka.«17.66»
