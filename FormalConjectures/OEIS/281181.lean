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
# OEIS A281181

OEIS A281181 is the sequence whose exponential generating function `C(x)` satisfies
`C(x) = cosh (∫ C(x)^3 dx)`. Seiichi Manyama's recurrence defines
`A(n, k) = (2 * n)! * [x^(2 * n)] C(x)^k` by `A(0, k) = 1` and
`A(n, k) = k * (k + 3) * A(n - 1, k + 6) - k * (k + 2) * A(n - 1, k + 4)`, with `a(n) = A(n, 1)`.
Peter Bala conjectured that for every positive integer `k`, the sequence reduced modulo `k` is
eventually periodic with a period dividing `phi(k)^2`.

*References:*
- [OEIS A281181](https://oeis.org/A281181)
-/

@[expose] public section

namespace OeisA281181

/-- Manyama's auxiliary array: `aux n k = (2 * n)! * [x^(2 * n)] C(x)^k`. -/
def aux : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k =>
    (k : ℤ) * (k + 3) * aux n (k + 6) - (k : ℤ) * (k + 2) * aux n (k + 4)

/-- OEIS A281181, given by `a(n) = aux n 1`. -/
def a (n : ℕ) : ℤ := aux n 1

/-- Bala's conjecture: for every positive integer `k`, the sequence `a(n)` modulo `k` is eventually
periodic with a period dividing `phi(k)^2`. -/
@[category research open, AMS 11]
theorem eventually_periodic_mod (k : ℕ) (hk : 0 < k) :
    ∃ N d : ℕ, 0 < d ∧ d ∣ (Nat.totient k) ^ 2 ∧
      ∀ n, N ≤ n → a (n + d) ≡ a n [ZMOD (k : ℤ)] := by
  sorry

end OeisA281181
