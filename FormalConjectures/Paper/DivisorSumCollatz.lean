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
# A divisor-sum analogue of the Collatz map

*Reference:* Ritesh Dwivedi and Rohit Yadav, *A Divisor-Sum Analogue of the Collatz Map*,
[arXiv:2506.01830](https://arxiv.org/abs/2506.01830) (2025/2026), Conjecture 1.1.
See also [OEIS A259846](https://oeis.org/A259846).

Let $\sigma(n) = \sum_{d \mid n} d$ denote the sum-of-divisors function. For a positive integer
$n$, define the arithmetic Collatz-type map
$$\mathfrak{R}(n) := \begin{cases} \sigma(n), & \text{if } n \text{ is odd,} \\ n / 2, & \text{if } n \text{ is even.} \end{cases}$$

Dwivedi and Yadav conjecture that the orbit of every positive integer under $\mathfrak{R}$
eventually reaches $1$ (which in particular implies that there is no odd $2^k$-perfect number
for any $k \ge 1$, including no odd perfect number).
-/

@[expose] public section

namespace DivisorSumCollatz

/-- The divisor-sum Collatz map $\mathfrak{R}(n)$: sends even $n$ to $n / 2$ and odd $n$ to
$\sigma(n) = \sum_{d \mid n} d$. -/
def divisorSumCollatz (n : ℕ) : ℕ :=
  if Even n then n / 2 else ∑ d ∈ n.divisors, d

/--
**Dwivedi–Yadav Conjecture (2025), Conjecture 1.1:**
For every positive integer $n$, there exists $k \in \mathbb{N}$ such that
$\mathfrak{R}^k(n) = 1$.
-/
@[category research open, AMS 11]
theorem divisor_sum_collatz_reaches_one (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, divisorSumCollatz^[k] n = 1 := by
  sorry

end DivisorSumCollatz
