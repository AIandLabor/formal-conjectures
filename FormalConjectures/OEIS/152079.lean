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
# OEIS A152079

Primes $p$ such that $A000695(p)$ is also prime. $A000695(n)$ is the Moser-de Bruijn sequence,
defined as the sum of $4^j$ for every $j$ such that the $j$-th bit of $n$ is 1.
It is conjectured that there are infinitely many such primes.

*References:*
- [OEIS A152079](https://oeis.org/A152079)
-/

@[expose] public section

namespace OeisA152079

/-- The Moser-de Bruijn function $f(n)$ defined as $\sum_{j=0}^{\infty} b_j 4^j$ where $n = \sum b_j 2^j$. -/
def moser (n : ℕ) : ℕ :=
  if n = 0 then 0 else n % 2 + 4 * moser (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero (by omega)) (by decide)

/-- Conjecture: There are infinitely many primes $p$ such that `moser p` is also prime. -/
@[category research open, AMS 11]
theorem infinite_moser_primes :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ Nat.Prime (moser p) := by
  sorry

/-- Verification that `moser 3 = 5`. 3 in binary is 11, so $4^0 + 4^1 = 1 + 4 = 5$. -/
@[category test, AMS 11]
theorem example_moser_three : moser 3 = 5 := by
  -- 3 = 1*2^0 + 1*2^1. Bits are [true, true]
  -- enum: [(0, true), (1, true)]
  -- sum 4^0 + 4^1 = 1 + 4 = 5
  native_decide

/-- Verification that `moser 5` is prime. 5 is 101 in binary, $4^0 + 4^2 = 1 + 16 = 17$. -/
@[category test, AMS 11]
theorem example_moser_five : Nat.Prime (moser 5) := by
  -- 5 = 1*2^0 + 0*2^1 + 1*2^2. Bits are [true, false, true]
  -- sum 4^0 + 4^2 = 1 + 16 = 17, which is prime.
  native_decide

end OeisA152079
