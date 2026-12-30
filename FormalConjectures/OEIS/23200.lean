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
# OEIS A023200

OEIS A023200 lists primes $p$ such that $p + 4$ is also prime (the smaller members of cousin prime
pairs). Jahangeer Kholdi and Farideh Firoozbakht conjectured that the sequence is infinite and that
for every $n \geq 1$, $a(n+1) < a(n)^{1 + 1/n}$, meaning that $a(n)^{1/n}$ is strictly decreasing.

*References:*
- [OEIS A023200](https://oeis.org/A023200)
-/

@[expose] public section

namespace OeisA023200

/-- A natural number $p$ is the smaller member of a cousin prime pair if both $p$ and $p + 4$
are prime. -/
def isCousinPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (p + 4)

/-- The $n$-th prime $p$ such that $p + 4$ is prime (OEIS A023200),
indexed starting from $n = 1$ with $a(1) = 3$. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth isCousinPrime (n - 1)

/-- The sequence of cousin primes is infinite and for every $n \geq 1$,
$a(n+1) < a(n)^{1 + 1/n}$. -/
@[category research open, AMS 11]
theorem oeis_A023200 :
    Set.Infinite {p : ℕ | isCousinPrime p} ∧
      ∀ n : ℕ, 1 ≤ n → (a (n + 1) : ℝ) < Real.rpow (a n : ℝ) (1 + 1 / (n : ℝ)) := by
  sorry

end OeisA023200
