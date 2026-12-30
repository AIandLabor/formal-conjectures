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
# Mathoverflow 13394

A bounded operator $T$ on a Banach space $X$ is a commutator if $T = AB - BA$ for some
bounded operators $A$ and $B$ on $X$. The conjecture is that there is an infinite-dimensional
Banach space $X$ such that every finite-rank commutator on $X$ has trace zero.

*References:*
- [MathOverflow 13394](https://mathoverflow.net/questions/13394)
-/

@[expose] public section

namespace Mathoverflow13394

/--
The trace of a finite-rank endomorphism, computed as the trace of its restriction to its
range. The ambient trace on an infinite-dimensional space is not used, because Mathlib's
`LinearMap.trace` is zero when the whole space has no finite basis.
-/
noncomputable def finiteRankTrace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) : ℝ :=
  LinearMap.trace ℝ (LinearMap.range T.toLinearMap)
    (LinearMap.codRestrict (LinearMap.range T.toLinearMap)
      (T.toLinearMap.domRestrict (LinearMap.range T.toLinearMap))
      (fun x => LinearMap.mem_range_self T.toLinearMap x.1))

/--
Does there exist an infinite-dimensional real Banach space such that every finite-rank
commutator of bounded operators has trace zero?
-/
@[category research open, question, AMS 46 47]
theorem mathoverflow_13394 :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E),
      ¬ FiniteDimensional ℝ E ∧
        ∀ T : E →L[ℝ] E,
          FiniteDimensional ℝ (LinearMap.range T.toLinearMap) →
            (∃ A B : E →L[ℝ] E, T = A * B - B * A) →
              finiteRankTrace T = 0 := by
  sorry

end Mathoverflow13394
