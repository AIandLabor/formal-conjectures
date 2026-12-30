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
# OEIS A000071

The sequence $a(n) = F_n - 1$, where $F_n$ is the $n$-th Fibonacci number.
Peter Bala conjectured in 2022 that for every positive odd integer $k$, the sequence
$n \mapsto a(k^n)$ for $n \geq 1$ is a strong divisibility sequence.
This means that $\gcd(a(k^n), a(k^m)) = a(k^{\gcd(n,m)})$ for all $n, m \geq 1$.

*References:*
- [OEIS A000071](https://oeis.org/A000071)
-/

@[expose] public section

namespace OeisA000071

/-- The $n$-th term of OEIS sequence A000071 is $a(n) = F_n - 1$. -/
def a (n : ℕ) : ℕ := Nat.fib n - 1

/-- Peter Bala conjectured in 2022 that for every positive odd integer $k$, the sequence
$n \mapsto a(k^n)$ is a strong divisibility sequence:
$\gcd(a(k^n), a(k^m)) = a(k^{\gcd(n,m)})$ for all $n, m \geq 1$. -/
@[category research open, AMS 11]
theorem strong_divisibility_conjecture :
    ∀ k n m : ℕ, Odd k → 1 ≤ n → 1 ≤ m →
      Nat.gcd (a (k ^ n)) (a (k ^ m)) = a (k ^ Nat.gcd n m) := by
  sorry

end OeisA000071

