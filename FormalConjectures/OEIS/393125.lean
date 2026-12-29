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
# OEIS A393125

Let $f(n) = n/2$ if $n$ is even, and $f(n) = 5n + 1$ if $n$ is odd.
The sequence $a(n)$ is defined as the maximum of the orbit of $n$ under $f$,
or $-1$ if the orbit is unbounded. It is conjectured that the orbit of 7
is unbounded.

*References:*
- [OEIS A393125](https://oeis.org/A393125)
-/

@[expose] public section

namespace OeisA393125

/-- The function $f(n) = n/2$ if $n$ is even, and $f(n) = 5n + 1$ if $n$ is odd. -/
def f (n : ℕ) : ℕ := if Even n then n / 2 else 5 * n + 1

/-- Conjecture: The orbit of 7 under $f$ is unbounded. -/
@[category research open, AMS 11]
theorem orbit_seven_unbounded :
    ∀ M : ℕ, ∃ k : ℕ, M < (f^[k]) 7 := by
  sorry

/-- Test: The orbit of 1 reaches 16 (f^[3] 1 = 16). -/
@[category test, AMS 11]
theorem orbit_one_test : (f^[3]) 1 = 16 := by
  -- 1 is odd: f(1) = 5(1) + 1 = 6
  -- 6 is even: f(6) = 6 / 2 = 3
  -- 3 is odd: f(3) = 5(3) + 1 = 16
  change (f^[2]) (f 1) = 16
  change (f^[2]) 6 = 16
  change f (f 6) = 16
  change f 3 = 16
  rfl

end OeisA393125
