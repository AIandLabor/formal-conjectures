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
# OEIS A167137

The sequence $a(n)$ is defined by the exponential generating function $P(e^x - 1)$, where $P(x)$
is the generating function for the partition numbers (OEIS A000041). Equivalently, $a(n)$ can
be expressed as the finite sum $a(n) = \sum_{k=0}^n p(k) S_2(n, k) k!$, where $p(k)$ is the number
of partitions of $k$ and $S_2(n, k)$ is the Stirling number of the second kind.

A conjecture by Peter Bala states that for any positive integer $k$, the sequence $a(n) \pmod k$
is eventually periodic, and the period $d$ divides the totient function $\phi(k)$.

*References:*
- [OEIS A167137](https://oeis.org/A167137)
-/

@[expose] public section

namespace OeisA167137

/-- The sequence OEIS A167137, where $a(n) = \sum_{k=0}^n p(k) S_2(n, k) k!$. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sum fun k =>
    Nat.card (Nat.Partition k) * Nat.stirlingSecond n k * Nat.factorial k

/-- For every positive integer $k$, the sequence $a(n) \pmod k$ is eventually periodic
with a period $d$ that divides $\phi(k)$. -/
@[category research open, AMS 5 11]
theorem periodic_mod_phi :
    ∀ k : ℕ, 0 < k →
      ∃ N d : ℕ, 0 < d ∧ d ∣ Nat.totient k ∧
        ∀ n : ℕ, N ≤ n → a (n + d) ≡ a n [MOD k] := by
  sorry

end OeisA167137
