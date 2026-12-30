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
# OEIS A085331

A sequence $k$ such that $\phi(\text{rev}(k)) = k$, where $\text{rev}(k)$ is the integer formed
by reversing the decimal digits of $k$. It is conjectured that this sequence is infinite.

*References:*
- [OEIS A085331](https://oeis.org/A085331)
-/

@[expose] public section

namespace OeisA085331

/-- Reverses the decimal digits of a natural number `n`. -/
def rev (n : ℕ) : ℕ :=
  (Nat.digits 10 n).foldl (fun acc d => acc * 10 + d) 0

/-- Proves that rev(12) = 21. -/
@[category test, AMS 11]
theorem rev_12_eq_21 : rev 12 = 21 := by
  decide

/-- Checks that phi(rev(12)) = phi(21) = 12. -/
@[category test, AMS 11]
theorem phi_rev_12_eq_12 : Nat.totient (rev 12) = 12 := by
  decide

/-- Conjecture that there are infinitely many $k$ such that $\phi(\text{rev}(k)) = k$. -/
@[category research open, AMS 11]
theorem oeis_a085331_infinite : ∀ N : ℕ, ∃ k : ℕ, N < k ∧ Nat.totient (rev k) = k := by
  sorry

end OeisA085331
