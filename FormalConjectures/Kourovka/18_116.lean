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
# Kourovka Notebook Problem 18.116

by P. Schmid

Given a finite 2-group $G$ of order $2^n$, does there exist a finite set $S$ of rational primes such that $|S| \le n$ and $G$ is a quotient group of the absolute Galois group of the maximal 2-extension of $\mathbb{Q}$ unramified outside $S \cup \{\infty\}$?

This is true for $p$-groups, $p$ odd, as noted by Serre.

*Reference:* [Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 18.116
-/

@[expose] public section

namespace Kourovka.«18_116»

/--
**Kourovka Notebook Problem 18.116.**

For a finite 2-group $G$ of order $2^n$, there is a set $S$ of at most $n$ rational primes and a finite Galois extension $K/\mathbb{Q}$, unramified at every rational prime outside $S$, such that $G$ is a quotient of $\mathrm{Gal}(K/\mathbb{Q})$.
-/
@[category research open, question, AMS 11 12 20]
theorem kourovka_18_116 :
    ∀ (G : Type) [Group G] [Fintype G] (n : ℕ),
      IsPGroup 2 G →
      Fintype.card G = 2 ^ n →
        ∃ S : Finset ℕ,
          S.card ≤ n ∧
          (∀ p ∈ S, p.Prime) ∧
          ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra ℚ K)
            (_ : IsGalois ℚ K),
            (∀ p : ℕ, p.Prime → p ∉ S →
              Algebra.IsUnramifiedIn (NumberField.RingOfIntegers K) (Ideal.span {(p : ℤ)})) ∧
            IsPGroup 2 (K ≃ₐ[ℚ] K) ∧
            ∃ f : (K ≃ₐ[ℚ] K) →* G, Function.Surjective f := by
  sorry

/-- The trivial group is a 2-group. -/
@[category test, AMS 20]
theorem trivial_is_two_group : IsPGroup 2 (Multiplicative (ZMod 1)) := by
  exact IsPGroup.of_card (n := 0) (by simp)

/-- $2^0 = 1$. -/
@[category test, AMS 11]
theorem two_pow_zero : (2 : ℕ) ^ 0 = 1 := rfl

/-- Two is prime. -/
@[category test, AMS 11]
theorem two_prime : Nat.Prime 2 := by
  decide

end Kourovka.«18_116»
