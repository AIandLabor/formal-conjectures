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
# Kourovka Problem 19.86

by A. N. Skiba

Let $\sigma$ be a partition of the primes. Suppose a finite group $G$ has a
$\sigma_i$-Hall subgroup for every part $\sigma_i$, and a subgroup $A$ meets every
such Hall subgroup in a $\sigma_i$-Hall subgroup of $A$. Must $A$ be
$\sigma$-subnormal in $G$?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 19.86.
-/

@[expose] public section

namespace Kourovka.«19.86»

/-- `σ` is a partition of the primes. -/
def IsPrimePartition (σ : Set (Set ℕ)) : Prop :=
  (∀ s ∈ σ, s.Nonempty ∧ ∀ p ∈ s, Nat.Prime p) ∧
  (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → Disjoint s t) ∧
  ∀ p, Nat.Prime p → ∃ s ∈ σ, p ∈ s

/-- Every prime divisor of `n` lies in `s`. -/
def IsPiNumber (s : Set ℕ) (n : ℕ) : Prop :=
  ∀ p, Nat.Prime p → p ∣ n → p ∈ s

/-- `H` is a Hall subgroup of `G` for the prime set `s`. -/
def IsHallFor {G : Type*} [Group G] (s : Set ℕ) (H : Subgroup G) : Prop :=
  IsPiNumber s (Nat.card H) ∧ IsPiNumber sᶜ H.index

/-- The largest normal subgroup of `B` contained in `A`, viewed inside `G`. -/
def coreIn {G : Type*} [Group G] (A B : Subgroup G) : Subgroup G :=
  ⨆ (N : Subgroup G) (_ : N ≤ B) (_ : N ≤ A) (_ : (N.subgroupOf B).Normal), N

/-- One step of a `σ`-subnormal chain from `A` to `B`. -/
def SigmaStep {G : Type*} [Group G] (σ : Set (Set ℕ)) (A B : Subgroup G) : Prop :=
  A ≤ B ∧
    ((A.subgroupOf B).Normal ∨
      ∃ s ∈ σ, IsPiNumber s (Nat.card B / Nat.card (coreIn A B)))

/-- `A` is `σ`-subnormal in `G` if a finite chain joins `A` to `G` by `σ`-steps. -/
def IsSigmaSubnormal {G : Type*} [Group G] (σ : Set (Set ℕ)) (A : Subgroup G) : Prop :=
  ∃ n : ℕ, ∃ C : ℕ → Subgroup G,
    C 0 = A ∧ C n = ⊤ ∧ ∀ i < n, SigmaStep σ (C i) (C (i + 1))

/--
**Kourovka 19.86.**

Suppose a finite group $G$ has a $\sigma_i$-Hall subgroup for every part of a prime
partition $\sigma$, and $A \le G$ meets every $\sigma_i$-Hall subgroup of $G$ in a
$\sigma_i$-Hall subgroup of $A$. Is $A$ $\sigma$-subnormal in $G$?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_86 :
    ∀ (σ : Set (Set ℕ)), IsPrimePartition σ →
      ∀ (G : Type) (_ : Group G) (_ : Finite G),
        (∀ s ∈ σ, ∃ H : Subgroup G, IsHallFor s H) →
          ∀ A : Subgroup G,
            (∀ s ∈ σ, ∀ H : Subgroup G, IsHallFor s H →
              IsHallFor s ((A ⊓ H).subgroupOf A)) →
              IsSigmaSubnormal σ A := by
  sorry

/-- The whole group is `σ`-subnormal in itself. -/
@[category test, AMS 20]
theorem top_sigmaSubnormal {G : Type*} [Group G] (σ : Set (Set ℕ)) :
    IsSigmaSubnormal σ (⊤ : Subgroup G) := by
  refine ⟨0, fun _ => ⊤, rfl, rfl, ?_⟩
  intro i hi
  omega

/-- A normal subgroup is `σ`-subnormal. -/
@[category test, AMS 20]
theorem normal_sigmaSubnormal {G : Type*} [Group G] (σ : Set (Set ℕ))
    (A : Subgroup G) (hA : A.Normal) : IsSigmaSubnormal σ A := by
  refine ⟨1, fun i => Nat.casesOn i A (fun _ => ⊤), rfl, rfl, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst this
  refine ⟨le_top, Or.inl ?_⟩
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer le_top).2 (by rw [Subgroup.normalizer_eq_top])

/-- Every prime is a prime. -/
@[category test, AMS 20]
theorem prime_two : Nat.Prime 2 := Nat.prime_two

end Kourovka.«19.86»
