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
# Saturated $k$-Sperner systems of minimum size

A family of subsets is $k$-Sperner if it contains no chain of $k+1$ sets under inclusion,
and saturated if it is maximal with that property.

Morrison, Noel and Scott showed that the minimum size of a saturated $k$-Sperner system
on a sufficiently large ground set is $2^{(1+o(1))ck}$ for some constant
$c \in [1/2, 1-\varepsilon]$. The problem is whether $c > 1/2$.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/saturated_k_sperner_systems_of_minimum_size)
* N. Morrison, J. A. Noel, A. Scott, On saturated $k$-Sperner systems, Electron. J. Combin. 21 (2014).
-/

@[expose] public section

namespace SaturatedKSperner

/-- `F` contains a chain of `k+1` sets under strict inclusion. -/
def HasChain {n : ℕ} (F : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ C : Fin (k + 1) → Finset (Fin n),
    (∀ i, C i ∈ F) ∧ ∀ i j, i < j → C i ⊂ C j

/-- A `k`-Sperner system contains no chain of `k+1` sets. -/
def IsKSperner {n : ℕ} (F : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ¬ HasChain F k

/-- A saturated `k`-Sperner system is a maximal `k`-Sperner system. -/
def IsSaturatedKSperner {n : ℕ} (F : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  IsKSperner F k ∧
    ∀ A : Finset (Fin n), A ∉ F → ¬ IsKSperner (insert A F) k

/--
**Saturated $k$-Sperner systems of minimum size.**

Is the exponent constant $c$ strictly larger than $1/2$? Equivalently, is there
$c > 1/2$ such that for every $\varepsilon > 0$ and all sufficiently large $k$,
every saturated $k$-Sperner system on a sufficiently large ground set has size at
least $2^{(c-\varepsilon)k}$.
-/
@[category research open, question, AMS 5]
theorem saturated_k_sperner_minimum_size :
    ∃ c : ℝ, 1 / 2 < c ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
          ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
            ∀ F : Finset (Finset (Fin n)), IsSaturatedKSperner F k →
              (2 : ℝ) ^ ((c - ε) * k) ≤ F.card := by
  sorry

/-- The empty family has no chain. -/
@[category test, AMS 5]
theorem empty_no_chain (n k : ℕ) : ¬ HasChain (∅ : Finset (Finset (Fin n))) k := by
  intro h
  rcases h with ⟨C, hC, _⟩
  simpa using hC 0

/-- The empty family is `k`-Sperner. -/
@[category test, AMS 5]
theorem empty_k_sperner (n k : ℕ) : IsKSperner (∅ : Finset (Finset (Fin n))) k :=
  empty_no_chain n k

/-- A singleton family has no chain of two sets. -/
@[category test, AMS 5]
theorem singleton_no_two_chain {n : ℕ} (A : Finset (Fin n)) :
    ¬ HasChain ({A} : Finset (Finset (Fin n))) 1 := by
  intro h
  rcases h with ⟨C, hC, hlt⟩
  have h0 : C 0 = A := by simpa using hC 0
  have h1 : C 1 = A := by simpa using hC 1
  have : C 0 ⊂ C 1 := hlt 0 1 (by decide)
  simp [h0, h1] at this

end SaturatedKSperner
