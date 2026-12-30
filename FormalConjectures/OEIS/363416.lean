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
# OEIS A363416

OEIS A363416 is given by `a(n) = (1 / sqrt 5)` times the imaginary part of
`Product_{k = 0..n} (1 + k * sqrt (-5))`. Following Moll's classification, a type 1 prime is a prime
that divides no term of the sequence. It is conjectured that, unlike in A105750, there are no
type 1 primes: every prime `p` divides some term of this sequence.

*References:*
- [OEIS A363416](https://oeis.org/A363416)
-/

@[expose] public section

namespace OeisA363416

/-- The pair `(x(n), y(n))` with `Product_{k = 0..n} (1 + k * sqrt (-5)) = x(n) + y(n) * sqrt (-5)`,
computed by the recurrence `x(n + 1) = x(n) - 5 * (n + 1) * y(n)`,
`y(n + 1) = y(n) + (n + 1) * x(n)`, starting from `(x(0), y(0)) = (1, 0)`. -/
def parts : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let q := parts n
    (q.1 - 5 * (n + 1) * q.2, q.2 + (n + 1) * q.1)

/-- OEIS A363416: the imaginary part of the product, divided by `sqrt 5`. -/
def a (n : ℕ) : ℤ := (parts n).2

/-- The conjecture: every prime `p` divides some term of the sequence. -/
@[category research open, AMS 11]
theorem every_prime_divides_some_term (p : ℕ) (hp : p.Prime) : ∃ n : ℕ, (p : ℤ) ∣ a n := by
  sorry

end OeisA363416
