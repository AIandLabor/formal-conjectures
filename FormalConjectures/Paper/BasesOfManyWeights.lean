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
# Bases of many weights

Schrijver and Seymour conjectured a matroidal common generalization of the
Cauchy--Davenport theorem and Kneser's theorem.

Let `G` be an additive abelian group and `stab(S) = {g | g + S = S}`.
If `M` is a matroid on `E`, `w : E → G`, `S` is the set of sums of the weights of the bases,
and `H = stab(S)`, then

`|S| ≥ |H| * (1 - rk(M) + ∑_{Q ∈ G/H} rk(w⁻¹(Q)))`.

The inequality is rewritten without subtraction:

`|S| + |H| * rk(M) ≥ |H| * (1 + ∑ rk(w⁻¹(Q)))`.

Cardinalities are taken in `ℕ∞`, so an infinite stabilizer is not sent to `0`.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/bases_of_many_weights).
-/

@[expose] public section

namespace BasesOfManyWeights

open scoped Pointwise

/-- The stabilizer of a set in an additive abelian group. -/
def stab {G : Type*} [AddCommGroup G] (S : Set G) : AddSubgroup G where
  carrier := {g | ∀ x, x ∈ S ↔ g + x ∈ S}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    change x ∈ S ↔ (a + b) + x ∈ S
    have ha' : ∀ x, x ∈ S ↔ a + x ∈ S := ha
    have hb' : ∀ x, x ∈ S ↔ b + x ∈ S := hb
    rw [hb' x, ha' (b + x), add_assoc]
  neg_mem' := by
    intro a ha x
    change x ∈ S ↔ -a + x ∈ S
    have ha' : ∀ x, x ∈ S ↔ a + x ∈ S := ha
    have := ha' (-a + x)
    simpa [add_assoc] using this.symm

/-- Sums of the weights of the bases of `M`. -/
def baseWeightSums {E G : Type*} [AddCommMonoid G] (M : Matroid E) (w : E → G) : Set G :=
  {s | ∃ B : Set E, M.IsBase B ∧ s = ∑ᶠ e ∈ B, w e}

/-- Rank of a set, valued in `ℕ∞`. -/
noncomputable def rk {E : Type*} (M : Matroid E) (X : Set E) : ℕ∞ :=
  M.eRk X

/--
**Bases of many weights.**

For a matroid `M` on a finite ground set and a weighting by an additive abelian group,
the set `S` of base-weight sums satisfies
`|S| + |H| rk(M) ≥ |H| (1 + ∑ rk(w⁻¹(Q)))`, where `H = stab(S)`.
-/
@[category research open, AMS 5]
theorem bases_of_many_weights
    {E G : Type*} [Fintype E] [AddCommGroup G]
    (M : Matroid E) (w : E → G) :
    let S := baseWeightSums M w
    let H := stab S
    S.encard + H.carrier.encard * rk M M.E ≥
      H.carrier.encard *
        (1 + ∑' Q : G ⧸ H, rk M {e | (QuotientAddGroup.mk (w e) : G ⧸ H) = Q}) := by
  sorry

/-- Zero stabilizes every set. -/
@[category test, AMS 5]
theorem zero_mem_stab {G : Type*} [AddCommGroup G] (S : Set G) : (0 : G) ∈ stab S :=
  (stab S).zero_mem

/-- The empty set has empty encard. -/
@[category test, AMS 5]
theorem encard_empty_set {G : Type*} : (∅ : Set G).encard = 0 := by
  simp

/-- A finite type has encard equal to its cardinality. -/
@[category test, AMS 5]
theorem encard_univ_fin (n : ℕ) : (Set.univ : Set (Fin n)).encard = n := by
  simp

/-- Rank is the extended rank. -/
@[category test, AMS 5]
theorem rk_eq_eRk {E : Type*} (M : Matroid E) (X : Set E) : rk M X = M.eRk X :=
  rfl

end BasesOfManyWeights
