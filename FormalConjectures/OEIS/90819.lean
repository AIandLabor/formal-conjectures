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
# OEIS A090819

OEIS A090819 lists the primes $p$ such that the $p$-th Fibonacci number is composite,
in increasing order. Charles Greathouse IV asked whether $a(n) \sim n \log n$.

*References:*
- [OEIS A090819](https://oeis.org/A090819)
-/

@[expose] public section

namespace OeisA090819

open Filter

/-- The increasing enumeration of primes $p$ for which $\operatorname{Fibonacci}(p)$ is not prime.
The index $n$ is zero-based, so `a 0` is the first such prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun p => Nat.Prime p ∧ ¬ Nat.Prime (Nat.fib p)) n

/-- Is $a(n) \sim n \log n$? The zero-based index is shifted by one. -/
@[category research open, AMS 11]
theorem asymptotic_n_log_n :
    Tendsto (fun n : ℕ => (a n : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log (n + 1))) atTop (nhds 1) := by
  sorry

end OeisA090819
