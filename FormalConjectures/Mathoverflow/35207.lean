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
# Mathoverflow 35207

Let $A$ be a unital $C^*$-algebra and let $a_1, \dots, a_n$ be a finite list of normal elements
in $A$ which (together with their adjoints) generate a norm-dense $\star$-subalgebra $B \subset A$.
Assume that each element of $B$ has finite spectrum. Must $A$ be finite-dimensional?

*References:*
- [MathOverflow 35207](https://mathoverflow.net/questions/35207)
-/

@[expose] public section

namespace Mathoverflow35207

/-- MathOverflow 35207: If a unital $C^*$-algebra $A$ has a dense $\star$-subalgebra generated
by a finite set of normal elements, and every element of that subalgebra has finite spectrum,
is $A$ finite-dimensional? -/
@[category research open, question, AMS 46]
theorem mathoverflow_35207
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [StarRing A] [CStarRing A] [StarModule ℂ A]
    (s : Set A) (hs : s.Finite) (h_norm : ∀ a ∈ s, Commute (star a) a)
    (h_dense : Dense (StarAlgebra.adjoin ℂ s : Set A))
    (h_spec : ∀ b ∈ StarAlgebra.adjoin ℂ s, (spectrum ℂ b).Finite) :
    FiniteDimensional ℂ A := by
  sorry

end Mathoverflow35207
