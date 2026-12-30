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
# OEIS A046528

Numbers that are a product of distinct Mersenne primes. A natural number $n$ is in this sequence 
if and only if it is a squarefree product of primes of the form $2^q - 1$. A conjecture states 
that $n$ is a product of distinct Mersenne primes if and only if there exist integers $a, b \geq 1$ 
such that $(\sigma(n))^b = (\tau(n))^a$, where $\sigma$ is the sum of divisors function and 
$\tau$ is the number of divisors function.

*References:*
- [OEIS A046528](https://oeis.org/A046528)
-/

open scoped ArithmeticFunction.sigma

@[expose] public section

namespace OeisA046528

/--
Predicate for a prime being a Mersenne prime.
A prime $p$ is a Mersenne prime if $p = 2^q - 1$ for some prime $q$.
-/
def IsMersennePrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p = 2 ^ q - 1

/--
Check if $n$ is a product of distinct Mersenne primes.
-/
def IsProductOfDistinctMersennePrimes (n : ℕ) : Prop :=
  n > 0 ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → IsMersennePrime p

/--
A natural number $n \geq 1$ is a product of distinct Mersenne primes if and only if there 
exist integers $a \geq 1$ and $b \geq 1$ such that $\sigma(n)^b = \tau(n)^a$.
-/
@[category research open, AMS 11]
theorem is_product_of_distinct_mersenne_primes_iff_sigma_tau_relation :
    ∀ n : ℕ, n ≥ 1 → (IsProductOfDistinctMersennePrimes n ↔
      ∃ a b : ℤ, a ≥ 1 ∧ b ≥ 1 ∧
        (σ 1 n : ℤ) ^ b.toNat = (Nat.card (Nat.divisors n) : ℤ) ^ a.toNat) := by
  sorry

end OeisA046528
