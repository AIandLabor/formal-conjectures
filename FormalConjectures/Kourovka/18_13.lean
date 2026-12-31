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
# Kourovka Problem 18.13

by D. B. A. Epstein

Is it true that $H = (\mathbb{Z}_3 \times \mathbb{Z}) * (\mathbb{Z}_2 \times \mathbb{Z})
= \langle x, y, z, t \mid x^3 = z^2 = [x, y] = [z, t] = 1 \rangle$ cannot be defined
by three relators in the generators $x, y, z, t$?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 18.13.
-/

@[expose] public section

open scoped commutatorElement

namespace Kourovka.«18.13»

/-- The four standard relators $x^3$, $z^2$, $[x,y]$ and $[z,t]$. -/
def standardRelators : Set (FreeGroup (Fin 4)) :=
  {FreeGroup.of 0 ^ 3, FreeGroup.of 2 ^ 2,
    (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹), (FreeGroup.of 2 * FreeGroup.of 3 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 3)⁻¹)}

/--
**Kourovka 18.13.**

The group defined by $x^3 = z^2 = [x,y] = [z,t] = 1$ cannot be defined by three
relators in the same four generators: no set of at most three words has the same
normal closure as the four standard relators.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_13 :
    ¬ ∃ R : Finset (FreeGroup (Fin 4)), R.card ≤ 3 ∧
      Subgroup.normalClosure (R : Set (FreeGroup (Fin 4))) =
        Subgroup.normalClosure standardRelators := by
  sorry

/-- The normal closure of the empty set is trivial. -/
@[category test, AMS 20]
theorem normalClosure_empty :
    Subgroup.normalClosure (∅ : Set (FreeGroup (Fin 4))) = ⊥ := by
  simp

/-- A generator cubed is a relator in the standard set. -/
@[category test, AMS 20]
theorem cube_mem_standard : FreeGroup.of (0 : Fin 4) ^ 3 ∈ standardRelators := by
  simp [standardRelators]

/-- The square of the third generator is a standard relator. -/
@[category test, AMS 20]
theorem square_mem_standard : FreeGroup.of (2 : Fin 4) ^ 2 ∈ standardRelators := by
  simp [standardRelators]

end Kourovka.«18.13»
