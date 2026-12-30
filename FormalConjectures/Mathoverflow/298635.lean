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
# Mathoverflow 298635

Let $X$ be a separable infinite-dimensional Banach space that is not isomorphic to a Hilbert
space. Pełczyński asked whether $X$ has an infinite-dimensional subspace with a Schauder basis
that is not complemented in $X$.

*References:*
- [MathOverflow 298635](https://mathoverflow.net/questions/298635)
-/

@[expose] public section

namespace Mathoverflow298635

/--
A closed subspace `Y` of `X` is complemented if there is a continuous linear projection of `X`
onto `Y`.
-/
def IsComplemented {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) : Prop :=
  ∃ P : X →L[ℝ] X, (∀ x, P (P x) = P x) ∧ LinearMap.range P.toLinearMap = Y

/--
`X` is linearly isomorphic to some real Hilbert space.
-/
def IsomorphicToHilbert (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (H : Type*) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
    Nonempty (X ≃L[ℝ] H)

/--
If `X` is a separable infinite-dimensional Banach space not isomorphic to a Hilbert space,
does `X` have an infinite-dimensional closed subspace with a Schauder basis that is not
complemented in `X`?
-/
@[category research open, question, AMS 46]
theorem mathoverflow_298635 :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [TopologicalSpace.SeparableSpace X],
      ¬ FiniteDimensional ℝ X → ¬ IsomorphicToHilbert X →
        ∃ Y : Submodule ℝ X, IsClosed (Y : Set X) ∧ ¬ FiniteDimensional ℝ Y ∧
          Nonempty (SchauderBasis ℝ Y) ∧ ¬ IsComplemented Y := by
  sorry

end Mathoverflow298635
