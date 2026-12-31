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
# Dividing up the unrestricted partitions

Start from the generating function
$\\prod_{k \\ge 1} \\sum_{j \\ge 0} x^{kj}$ of the unrestricted partition function.
Change some of the plus signs to minus signs. Can the signs be chosen so that every
coefficient of the resulting series is $1$, $-1$, or $0$?

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/dividing_up_the_unrestricted_partitions).
-/

@[expose] public section

namespace DividingUpUnrestrictedPartitions

/--
The coefficient of $x^n$ in the finite product
$\\prod_{k=1}^{n} \\sum_{j=0}^{\\lfloor n/k \\rfloor} \\varepsilon(k,j) x^{kj}$.
Factors with $k > n$ cannot affect degree $n$.
-/
noncomputable def signedCoeff (ε : ℕ → ℕ → ℤ) (n : ℕ) : ℤ :=
  PowerSeries.coeff n <|
    ∏ k ∈ Finset.Icc 1 n,
      ∑ j ∈ Finset.range (n / k + 1),
        PowerSeries.C (ε k j) * PowerSeries.X ^ (k * j)

/-- A sign choice assigns $±1$ to every term, with the constant term positive. -/
def IsSignChoice (ε : ℕ → ℕ → ℤ) : Prop :=
  (∀ k j, ε k j = 1 ∨ ε k j = -1) ∧ ∀ k, ε k 0 = 1

/--
**Dividing up the unrestricted partitions.**

There is a choice of signs in the partition generating product such that every
coefficient is $1$, $-1$, or $0$.
-/
@[category research open, AMS 5 11]
theorem dividing_up_unrestricted_partitions :
    ∃ ε : ℕ → ℕ → ℤ, IsSignChoice ε ∧
      ∀ n : ℕ, signedCoeff ε n = 1 ∨ signedCoeff ε n = -1 ∨ signedCoeff ε n = 0 := by
  sorry

/-- The constant choice of plus signs is a sign choice. -/
@[category test, AMS 5]
theorem plus_signs : IsSignChoice (fun _ _ => 1) := by
  constructor
  · intro k j
    exact Or.inl rfl
  · intro k
    rfl

/-- The constant term of any sign choice is $1$. -/
@[category test, AMS 5]
theorem signedCoeff_zero (ε : ℕ → ℕ → ℤ) (_hε : IsSignChoice ε) : signedCoeff ε 0 = 1 := by
  simp [signedCoeff]

/-- There is at least one sign choice. -/
@[category test, AMS 5]
theorem exists_signChoice : ∃ ε : ℕ → ℕ → ℤ, IsSignChoice ε :=
  ⟨fun _ _ => 1, plus_signs⟩

end DividingUpUnrestrictedPartitions
