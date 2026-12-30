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
# OEIS A305550

OEIS A305550 is the expansion of the e.g.f. `Product_{k>=1} (1 + (exp(x) - 1)^k)`. It is the
Stirling transform of A088311, where A088311(k) = k! times the number of partitions of k into
distinct parts. Peter Bala conjectured that for every positive integer `k`, the sequence obtained
by reducing `a(n)` modulo `k` is eventually periodic with a period dividing `phi(k)`.

*References:*
- [OEIS A305550](https://oeis.org/A305550)
-/

@[expose] public section

namespace OeisA305550

/-- The number of partitions of `n` into distinct parts, computed by deciding for each part
`j = 1, ..., m` whether it is used. Here `m` is an upper bound on the largest allowed part. -/
def distinctFrom : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, m + 1 =>
    distinctFrom (n + 1) m +
      (if m + 1 ≤ n + 1 then distinctFrom (n + 1 - (m + 1)) m else 0)

/-- OEIS A088311: `k!` times the number of partitions of `k` into distinct parts. -/
def a088311 (k : ℕ) : ℕ := k.factorial * distinctFrom k k

/-- OEIS A305550: the Stirling transform of A088311,
`a(n) = ∑ k ∈ {0, ..., n}, S(n, k) * A088311(k)`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * a088311 k

/-- Bala's conjecture: for every positive integer `k`, the sequence `a(n)` modulo `k` is eventually
periodic with a period dividing `Nat.totient k`. -/
@[category research open, AMS 11]
theorem eventually_periodic_mod (k : ℕ) (hk : 0 < k) :
    ∃ N d : ℕ, 0 < d ∧ d ∣ Nat.totient k ∧ ∀ n, N ≤ n → a (n + d) % k = a n % k := by
  sorry

end OeisA305550
