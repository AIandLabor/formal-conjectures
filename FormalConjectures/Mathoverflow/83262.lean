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
# Mathoverflow 83262

Gowers and Maurey constructed a Banach space $X$ isomorphic to its cube $X^3$ but not
to its square $X^2$. A related question asks whether there exists a Banach space $X$
such that $X$ is not isomorphic to $X^2$, but $X^2$ is isomorphic to $X^3$.

*References:*
- [MathOverflow 83262](https://mathoverflow.net/questions/83262)
-/

@[expose] public section

namespace Mathoverflow83262

/-- A bundled real Banach space. -/
structure RealBanachSpace where
  /-- The underlying carrier type. -/
  carrier : Type
  /-- The normed additive commutative group structure. -/
  [instNormedAddCommGroup : NormedAddCommGroup carrier]
  /-- The real normed space structure. -/
  [instNormedSpace : NormedSpace ℝ carrier]
  /-- Completeness of the normed space. -/
  [instCompleteSpace : CompleteSpace carrier]

attribute [instance] RealBanachSpace.instNormedAddCommGroup
attribute [instance] RealBanachSpace.instNormedSpace
attribute [instance] RealBanachSpace.instCompleteSpace

/-- Coercion from `RealBanachSpace` to its underlying type. -/
instance : CoeSort RealBanachSpace Type where
  coe := RealBanachSpace.carrier

/--
There exists a real Banach space $X$ such that $X$ is not linearly isomorphic to $X^2$,
but $X^2$ is linearly isomorphic to $X^3 \cong (X^2) \times X$.
-/
@[category research open, question, AMS 46]
theorem mathoverflow_83262 :
    ∃ X : RealBanachSpace,
      IsEmpty (X ≃L[ℝ] X × X) ∧ Nonempty (X × X ≃L[ℝ] (X × X) × X) := by
  sorry

end Mathoverflow83262
