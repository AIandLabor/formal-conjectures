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
# OEIS A372880

The sequence $a(n)$ is defined by $a(1) = 1$, $a(2) = 3$, and for $n > 2$, $a(n)$ is the smallest
proper multiple of $a(n-1)$ such that $a(n-2)$ is a subsequence of the digits of $a(n)$. It is
conjectured that the ratio $a(n+1)/a(n)$ tends to infinity as $n$ tends to infinity.

*References:*
- [OEIS A372880](https://oeis.org/A372880).
-/

@[expose] public section

namespace OeisA372880

/-- The decimal digits of `small` occur in order, not necessarily contiguously,
among the decimal digits of `big`. -/
def ContainsSub (big small : ℕ) : Prop :=
  List.Sublist (Nat.digits 10 small) (Nat.digits 10 big)

/-- Defines the property of the sequence $a(n)$ as described in OEIS A372880. -/
def Follows (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 3 ∧ ∀ n, 3 ≤ n →
    (∃ k, 2 ≤ k ∧ a n = k * a (n - 1)) ∧
    ContainsSub (a n) (a (n - 2)) ∧
    ∀ m, (∃ k, 2 ≤ k ∧ m = k * a (n - 1)) → ContainsSub m (a (n - 2)) → a n ≤ m

/-- 
Conjecture: The ratio of successive terms of the OEIS A372880 sequence tends to infinity.
-/
@[category research open, AMS 11]
theorem ratio_tendsto_atTop : ∀ a : ℕ → ℕ, Follows a →
    Filter.Tendsto (fun n => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop Filter.atTop := by
  sorry

end OeisA372880
