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
# OEIS A251964

For a prime `p`, let `s(p, k)` be the odd part of the sum of the decimal digits of `p^k`. OEIS
A251964 lists the primes `p` for which the least `k` with `5 ∣ s(p, k)` satisfies `s(p, k) = 5`.
It is conjectured that such a `k` exists for every prime `p`.

*References:*
- [OEIS A251964](https://oeis.org/A251964)
-/

@[expose] public section

namespace OeisA251964

/-- The sum of the decimal digits of `n`. -/
def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- The odd part of `m`: `m` divided by the largest power of `2` dividing `m`. -/
def oddPart (m : ℕ) : ℕ := m / 2 ^ (padicValNat 2 m)

/-- The conjecture: for every prime `p` there is some `k` such that `5` divides the odd part of the
decimal digit sum of `p^k`. -/
@[category research open, AMS 11]
theorem exists_exponent (p : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, 5 ∣ oddPart (digitSum (p ^ k)) := by
  sorry

end OeisA251964
