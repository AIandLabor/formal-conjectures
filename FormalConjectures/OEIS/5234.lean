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
# OEIS A005234

OEIS A005234 lists primes $p$ such that $1 + p\#$ is prime, where $p\#$ is the primorial
of $p$ (the product of all primes less than or equal to $p$). Thomas Ordowski
conjectured that for such primes, the next prime after $p\# + 1$ is less than $p\# + p^2$.

*References:*
- [OEIS A005234](https://oeis.org/A005234)
-/

@[expose] public section

namespace OeisA005234

/--
Thomas Ordowski conjectured that if $P = p\#$ is the primorial of a prime $p$
and $P + 1$ is prime, then the smallest prime strictly greater than $P + 1$
is less than $P + p^2$.
-/
@[category research open, AMS 11]
theorem ordowski_conjecture :
    ∀ p : ℕ, Nat.Prime p → Nat.Prime ((∏ q ∈ Finset.range (p + 1) with q.Prime, q) + 1) →
      sInf {q : ℕ | (∏ q ∈ Finset.range (p + 1) with q.Prime, q) + 1 < q ∧ q.Prime} < (∏ q ∈ Finset.range (p + 1) with q.Prime, q) + p ^ 2 := by
  sorry

end OeisA005234

