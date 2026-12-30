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
# OEIS A087711

Let $a(n)$ be the smallest integer $k$ such that $k-n$ and $k+n$ are both prime.
Let $b(n)$ be the smallest integer $m$ such that $\phi(m-n) + \sigma(m+n) = 2n$.
Let $c(n)$ be the smallest integer $m$ such that $\phi(m+n) + \sigma(m-n) = 2n$.
Let $d(n)$ be the smallest integer $m$ such that
$\phi(m-n) + \sigma(m+n) = \phi(m+n) + \sigma(m-n)$.

It is conjectured that for every positive integer $n$, $a(n) = b(n) = c(n) = d(n)$.

*References:*
- [OEIS A087711](https://oeis.org/A087711)
-/

open scoped ArithmeticFunction.sigma

@[expose] public section

namespace OeisA087711

/-- The set of integers $k > n$ such that $k-n$ and $k+n$ are prime. -/
def SetA (n : ℕ) : Set ℕ := {k | n < k ∧ Nat.Prime (k - n) ∧ Nat.Prime (k + n)}

/-- The set of integers $m > n$ such that $\phi(m-n) + \sigma(m+n) = 2n$. -/
def SetB (n : ℕ) : Set ℕ := {m | n < m ∧ Nat.totient (m - n) + σ 1 (m + n) = 2 * n}

/-- The set of integers $m > n$ such that $\phi(m+n) + \sigma(m-n) = 2n$. -/
def SetC (n : ℕ) : Set ℕ := {m | n < m ∧ Nat.totient (m + n) + σ 1 (m - n) = 2 * n}

/-- The set of integers $m > n$ such that $\phi(m-n) + \sigma(m+n) = \phi(m+n) + \sigma(m-n)$. -/
def SetD (n : ℕ) : Set ℕ :=
  {m | n < m ∧ Nat.totient (m - n) + σ 1 (m + n) = Nat.totient (m + n) + σ 1 (m - n)}

/--
The conjecture that for each $n \geq 1$, the smallest elements of the sets
SetA, SetB, SetC, and SetD are equal, provided they are non-empty.
-/
@[category research open, AMS 11]
theorem oeis_a087711_conjecture :
    ∀ n : ℕ, n ≥ 1 →
      sInf (SetA n) = sInf (SetB n) ∧
      sInf (SetB n) = sInf (SetC n) ∧
      sInf (SetC n) = sInf (SetD n) := by
  sorry

end OeisA087711
