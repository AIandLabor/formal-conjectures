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
# OEIS A087919

Let $p_n$ denote the $n$-th prime, with $p_1 = 2$. OEIS A087919 lists the indices $n \geq 1$ for
which there is at least one twin prime pair $(q, q + 2)$ strictly between $p_{p_n}$ and
$p_{p_{n+1}}$ (i.e., $p_{p_n} < q$ and $q + 2 < p_{p_{n+1}}$). It is an open question whether
there are infinitely many $n \geq 1$ for which no such twin prime pair exists.

*References:*
- [OEIS A087919](https://oeis.org/A087919).
-/

@[expose] public section

namespace OeisA087919

/-- Are there infinitely many $n \geq 1$ such that there is no twin prime pair $(q, q + 2)$ with
$p_{p_n} < q$ and $q + 2 < p_{p_{n+1}}$? -/
@[category research open, AMS 11]
theorem oeis_a087919 :
    Set.Infinite {n : ℕ | 1 ≤ n ∧
      ¬ ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (q + 2) ∧
        Nat.nth Nat.Prime (Nat.nth Nat.Prime (n - 1) - 1) < q ∧
        q + 2 < Nat.nth Nat.Prime (Nat.nth Nat.Prime n - 1)} := by
  sorry

end OeisA087919
