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
# Kourovka Problem 18.109

A group has Kazhdan's property (T) when the trivial representation is isolated in its unitary
dual. Equivalently, there is a finite set of group elements and a positive tolerance such that
every unitary representation with a unit vector moved by less than that tolerance by the finite
set has a nonzero invariant vector.

A. Jaikin-Zapirain asked whether a group with property (T) can map homomorphically onto
infinitely many simple groups of Lie type of rank one. It is known that a group mapping onto
`PSL(2, q)` for infinitely many `q` does not have property (T), and that some property (T) group
maps onto every simple group of Lie type of rank at least two.

The finite simple groups of Lie type of rank one are `PSL(2, q)` for `q ≥ 4`, the projective
special unitary groups `PSU(3, q)` for `q ≥ 3`, the Suzuki groups `Sz(q)` for `q = 2^(2n+1)`
with `n ≥ 1`, and the small Ree groups `²G₂(q)` for `q = 3^(2n+1)` with `n ≥ 1`.

*References:*
* A. Jaikin-Zapirain, The Kourovka Notebook, Problem 18.109.
-/

@[expose] public section

open scoped MatrixGroups

namespace Kourovka.«18.109»

/-- A unitary representation of `G` on a complex Hilbert space. -/
abbrev UnitaryRep (G : Type*) [Group G] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  G →* (H ≃ₗᵢ[ℂ] H)

/-- Kazhdan's property (T), via a finite Kazhdan set. -/
def HasKazhdanPropertyT (G : Type*) [Group G] : Prop :=
  ∃ (Q : Finset G) (ε : ℝ), 0 < ε ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ρ : UnitaryRep G H) (v : H), ‖v‖ = 1 →
        (∀ g ∈ Q, ‖ρ g v - v‖ < ε) →
          ∃ w : H, w ≠ 0 ∧ ∀ g : G, ρ g w = w

/-- The projective special unitary group `PSU(3, K)`, as `SU(3, K)` modulo its centre.
The star on `K` is required separately to be the Frobenius involution. -/
abbrev PSU3 (K : Type*) [CommRing K] [StarRing K] :=
  Matrix.specialUnitaryGroup (Fin 3) K ⧸
    Subgroup.center (Matrix.specialUnitaryGroup (Fin 3) K)

/-- `K` is a finite field of order `q^2` with `q ≥ 3`, and its star is the `q`-power Frobenius.
This excludes the identity star, which would turn the unitary group into an orthogonal group. -/
def IsUnitaryField (K : Type*) [Field K] [StarRing K] : Prop :=
  Finite K ∧ ∃ q : ℕ, 3 ≤ q ∧ Nat.card K = q ^ 2 ∧ ∀ x : K, star x = x ^ q

/-- A Suzuki group `Sz(2^(2n+1))` with `n ≥ 1`. These are the finite simple groups whose order
is not divisible by `3` and equals `q^2 (q^2 + 1) (q - 1)` for such a `q`. -/
def IsSuzukiGroup (S : Type*) [Group S] : Prop :=
  Finite S ∧ IsSimpleGroup S ∧ ¬ 3 ∣ Nat.card S ∧
    ∃ n : ℕ, 1 ≤ n ∧
      Nat.card S =
        let q := 2 ^ (2 * n + 1)
        q ^ 2 * (q ^ 2 + 1) * (q - 1)

/-- A small Ree group `²G₂(3^(2n+1))` with `n ≥ 1`, recorded by simplicity and order
`q^3 (q^3 + 1) (q - 1)`. -/
def IsSmallReeGroup (S : Type*) [Group S] : Prop :=
  Finite S ∧ IsSimpleGroup S ∧
    ∃ n : ℕ, 1 ≤ n ∧
      Nat.card S =
        let q := 3 ^ (2 * n + 1)
        q ^ 3 * (q ^ 3 + 1) * (q - 1)

/-- A finite simple group of Lie type of rank one. -/
def IsRankOneSimpleLieType (S : Type*) [Group S] : Prop :=
  (∃ (K : Type) (_ : Field K) (_ : Finite K), 4 ≤ Nat.card K ∧ Nonempty (S ≃* PSL(2, K))) ∨
  (∃ (K : Type) (_ : Field K) (_ : StarRing K), IsUnitaryField K ∧
      Nonempty (S ≃* PSU3 K)) ∨
  IsSuzukiGroup S ∨ IsSmallReeGroup S

/-- `S` is a quotient of `G`. -/
def IsQuotientOf (G S : Type*) [Group G] [Group S] : Prop :=
  ∃ f : G →* S, Function.Surjective f

/--
**Kourovka 18.109.**

Is it true that a group with Kazhdan's property (T) cannot have infinitely many pairwise
non-isomorphic quotients that are simple groups of Lie type of rank one?
-/
@[category research open, question, AMS 20 22]
theorem kourovka_18_109 :
    ∀ (G : Type) [Group G], HasKazhdanPropertyT G →
      ¬ ∃ (S : ℕ → Type) (inst : ∀ i, Group (S i)),
        (∀ i, @IsRankOneSimpleLieType (S i) (inst i)) ∧
        (∀ i, @IsQuotientOf G (S i) _ (inst i)) ∧
        ∀ i j, i ≠ j → ¬ Nonempty (@MulEquiv (S i) (S j) (inst i).toMul (inst j).toMul) := by
  sorry

/-- The trivial group has Kazhdan's property (T), with empty Kazhdan set. -/
@[category test, AMS 22]
theorem punit_propertyT : HasKazhdanPropertyT PUnit := by
  refine ⟨∅, 1, by norm_num, ?_⟩
  intro H _ _ _ ρ v hv _
  refine ⟨v, ?_, ?_⟩
  · intro h
    have : ‖v‖ = 0 := by simp [h]
    linarith
  · intro g
    have hg : g = 1 := Subsingleton.elim _ _
    rw [hg, map_one]
    rfl

/-- Every group is a quotient of itself. -/
@[category test, AMS 20]
theorem quotient_self (G : Type*) [Group G] : IsQuotientOf G G :=
  ⟨MonoidHom.id G, Function.surjective_id⟩

/-- The trivial group is finite. -/
@[category test, AMS 20]
theorem punit_finite : Finite PUnit := inferInstance

/-- A group is not isomorphic to a different group if no isomorphism exists. -/
@[category test, AMS 20]
theorem empty_iso_symm {S T : Type*} [Group S] [Group T] (h : IsEmpty (S ≃* T)) :
    IsEmpty (T ≃* S) :=
  ⟨fun e => h.false e.symm⟩

end Kourovka.«18.109»
