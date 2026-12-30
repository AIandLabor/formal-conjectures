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
# OEIS A068232

Let $p_k$ denote the $k$-th prime, with $p_1 = 2$. OEIS A068232 describes the smallest prime $p$
such that $p$ and the next $n-1$ primes are all congruent to 1 modulo 12. Dickson's conjecture
implies that such a sequence exists for every $n \geq 1$.

*References:*
- [OEIS A068232](https://oeis.org/A068232)
-/

@[expose] public section

namespace OeisA068232

/-- For every $n \geq 1$, there exists an index $i$ such that for all $j \in \{0, \dots, n-1\}$,
the prime $p_{i+j}$ is congruent to 1 modulo 12. -/
@[category research open, AMS 11]
theorem conjecture_existence_of_prime_sequence :
    ∀ n : ℕ, 1 ≤ n → ∃ i : ℕ, 1 ≤ i ∧
      ∀ j : Fin n, Nat.nth Nat.Prime (i + j - 1) % 12 = 1 := by
  sorry

end OeisA068232
