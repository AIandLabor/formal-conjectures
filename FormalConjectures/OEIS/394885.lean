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
# OEIS A394885

OEIS A394885 lists the terms of A099308 for which A051903 obtains the value `n` for the first time.
A099308 lists the numbers `m` whose `k`-th arithmetic derivative is zero for some `k`, and
A051903(`m`) is the maximum exponent in the prime factorization of `m`. Since A099308 is listed in
increasing order, `a(n)` is the least such `m` with maximum exponent `n`. It is conjectured that
the sequence is strictly increasing and well defined for all `n`.

*References:*
- [OEIS A394885](https://oeis.org/A394885)
-/

@[expose] public section

namespace OeisA394885

/-- The arithmetic derivative of `n`, given by `n' = ∑ p ∈ n.primeFactors, (n / p) * v_p(n)`. -/
def arithDeriv (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, (n / p) * n.factorization p

/-- `m` belongs to A099308 when some iterate of the arithmetic derivative of `m` is zero. -/
def EventuallyZero (m : ℕ) : Prop := ∃ k : ℕ, arithDeriv^[k] m = 0

/-- A051903: the maximum exponent in the prime factorization of `m` (`0` for `m = 0` and
`m = 1`). -/
def maxExponent (m : ℕ) : ℕ := m.primeFactors.sup fun p => m.factorization p

/-- OEIS A394885: the least term of A099308 whose maximum prime-factor exponent is `n`, or `0` if
no such term exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  open Classical in
  if h : ∃ m, EventuallyZero m ∧ maxExponent m = n then Nat.find h else 0

/-- The conjecture: `a(n)` is well defined for every `n`, and the sequence is strictly
increasing. -/
@[category research open, AMS 11]
theorem well_defined_and_strict_mono :
    (∀ n : ℕ, ∃ m : ℕ, EventuallyZero m ∧ maxExponent m = n) ∧ ∀ n : ℕ, a n < a (n + 1) := by
  sorry

end OeisA394885
