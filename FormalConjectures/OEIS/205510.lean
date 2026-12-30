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
# OEIS A205510

OEIS A205510 is the binary Hamming distance between the consecutive primes `prime(n)` and
`prime(n+1)`. A pair of consecutive primes whose binary expansions differ in exactly one bit is
called a Hamming twin pair. It is conjectured that there are infinitely many Hamming twin pairs.

*References:*
- [OEIS A205510](https://oeis.org/A205510)
-/

@[expose] public section

namespace OeisA205510

/-- The least prime strictly larger than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q : ℕ | p < q ∧ q.Prime}

/-- The binary Hamming distance between `n` and `m`: the number of bit positions at which their
binary expansions differ. -/
def hammingDistance (n m : ℕ) : ℕ :=
  ((List.range (max n.size m.size)).filter fun i => n.testBit i != m.testBit i).length

/-- It is conjectured that there are infinitely many primes `p` such that the binary Hamming
distance between `p` and the next prime is `1`. -/
@[category research open, AMS 11]
theorem hamming_twin_primes_infinite :
    {p : ℕ | p.Prime ∧ hammingDistance p (nextPrime p) = 1}.Infinite := by
  sorry

end OeisA205510
