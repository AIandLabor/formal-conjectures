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
# OEIS A339465

Primes $p$ such that $(p-1)/P^+(p-1) = 2^q \cdot 3^r$ with $q, r \geq 1$, where $P^+(m)$
is the greatest prime factor of $m$ (A006530). Paul Erdős conjectured that there
are infinitely many such primes.

*References:*
- [OEIS A339465](https://oeis.org/A339465)
- Richard K. Guy, "Unsolved Problems in Number Theory", Section A17.
-/

@[expose] public section

namespace OeisA339465

/-- The condition that a prime $p$ satisfies $(p-1)/P^+(p-1) = 2^q \cdot 3^r$
for some $q, r \geq 1$. -/
def Good (p : Nat) : Prop :=
  p.Prime ∧ ∃ q r : Nat, 1 ≤ q ∧ 1 ≤ r ∧ (p - 1) = Nat.maxPrimeFac (p - 1) * (2^q * 3^r)

/-- The set of primes $p$ such that $(p-1)/P^+(p-1) = 2^q \cdot 3^r$ is infinite. -/
@[category research open, AMS 11]
theorem infinite_erdos_primes : {p : Nat | Good p}.Infinite := by
  sorry

end OeisA339465
