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
# OEIS A186253

Let $u(n)$ be the sequence defined by $u(1)=1$ and $u(n) = |u(n-1) - \gcd(u(n-1), n-1)|$ for $n > 1$.
The sequence $a(n)$ is defined as the indices $n$ where $u(n) = 0$.
It is conjectured that for $n \geq 1$, if $u(n) = 0$, then $n$ is prime.

*References:*
- [OEIS A186253](https://oeis.org/A186253)
-/

@[expose] public section

namespace OeisA186253

/-- The sequence $u(n)$ defined by $u(1)=1$ and $u(n+1) = |u(n) - \gcd(u(n), n)|$. -/
def u : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 1 => Nat.dist (u n) (Nat.gcd (u n) n)

/-- Conjecture: For all $n > 1$, if $u(n) = 0$, then $n$ is a prime number. -/
@[category research open, AMS 11]
theorem oeis_a186253_conjecture :
    ∀ n : ℕ, 1 < n → u n = 0 → Nat.Prime n := by
  sorry

end OeisA186253
