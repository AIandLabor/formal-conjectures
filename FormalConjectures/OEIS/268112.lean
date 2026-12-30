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
# OEIS A268112

The sequence A268112 consists of integers $k$ for which the numerator of the $k$-th harmonic
number $H_k = \sum_{i=1}^k 1/i$ is divisible by the third power of a prime $p < k$.
It is a widely believed conjecture that for any prime $p$ and integer $k > 0$,
the $p$-adic valuation of $H_k$ satisfies $v_p(H_k) < 4$.

*References:*
- [OEIS A268112](https://oeis.org/A268112)
- C. Krattenhaler and T. Rivoal, "On the integrality of certain series of harmonic numbers," 2007.
-/

@[expose] public section

namespace OeisA268112

/-- The $k$-th harmonic number $H_k = \sum_{i=1}^k 1/i$. -/
def harmonic (k : ℕ) : ℚ := ∑ i ∈ Finset.range k, (1 : ℚ) / (i + 1)

/-- 
Conjecture: For any prime $p$ and integer $k \geq 1$, the $p$-adic valuation 
of the $k$-th harmonic number is strictly less than 4.
-/
@[category research open, AMS 11]
theorem no_harmonic_valuation_ge_four :
    ∀ k : ℕ, ∀ p : ℕ, k > 0 → Nat.Prime p → padicValRat p (harmonic k) < 4 := by
  sorry

end OeisA268112
