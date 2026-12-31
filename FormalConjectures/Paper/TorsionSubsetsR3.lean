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
# Fundamental group torsion for subsets of Euclidean 3-space

Does there exist a subset of $\mathbb{R}^3$ such that its fundamental group has an element of finite order?

The corresponding problem in $\mathbb{R}^2$ has a negative answer. In dimensions $n \ge 4$ the answer is positive.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/torsion_for_subsets_of_mathbb_r_3)
-/

@[expose] public section

namespace TorsionSubsetsR3

/--
**Fundamental group torsion for subsets of Euclidean 3-space.**

There is a subset $X \subseteq \mathbb{R}^3$ and a point $x \in X$ such that $\pi_1(X, x)$ has a non-identity element of finite order.
-/
@[category research open, question, AMS 55]
theorem torsion_subsets_r3 :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 3))) (x : X) (g : FundamentalGroup X x),
      g ≠ 1 ∧ IsOfFinOrder g := by
  sorry

/-- The identity has finite order. -/
@[category test, AMS 55]
theorem one_fin_order : IsOfFinOrder (1 : Multiplicative (ZMod 1)) :=
  IsOfFinOrder.one

/-- Euclidean 3-space is three-dimensional. -/
@[category test, AMS 55]
theorem fin_three : Fintype.card (Fin 3) = 3 := by
  decide

/-- A positive finite order is at least one. -/
@[category test, AMS 55]
theorem one_le_two : (1 : ℕ) ≤ 2 := by
  decide

end TorsionSubsetsR3
