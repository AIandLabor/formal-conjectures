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
# OEIS A183069

The sequence $a(n)$ (OEIS A183069) is defined for $n \ge 1$ by
$$a(n) = \frac{1}{n} \sum_{k=0}^n (n - k) \binom{n + k - 1}{k}^2.$$
Peter Bala conjectured that the sequence satisfies the supercongruences
$$a(n p^k) \equiv a(n p^{k-1}) \pmod{p^{3k}}$$
for all primes $p \ge 5$ and positive integers $n$ and $k$.

*References:*
- [OEIS A183069](https://oeis.org/A183069).
-/

@[expose] public section

namespace OeisA183069

/-- The sequence OEIS A183069:
$a(n) = \frac{1}{n} \sum_{k=0}^n (n - k) \binom{n + k - 1}{k}^2$. -/
def a (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.range (n + 1), (n - k) * Nat.choose (n + k - 1) k ^ 2) / n

/-- Peter Bala's supercongruence conjecture for OEIS A183069:
$a(n p^k) \equiv a(n p^{k-1}) \pmod{p^{3k}}$ for primes $p \ge 5$ and $n, k \ge 1$. -/
@[category research open, AMS 5 11]
theorem bala_conjecture (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [MOD p ^ (3 * k)] := by
  sorry

end OeisA183069
