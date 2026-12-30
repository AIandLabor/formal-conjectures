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
# OEIS A357332

Landau's function `g(n) = A000793(n)` is the maximum of `lcm` of the parts of a partition of `n`.
OEIS A357332 is the $2$-adic valuation of `g(n)`. It is asked whether this valuation tends to
infinity as `n` tends to infinity.

*References:*
- [OEIS A357332](https://oeis.org/A357332)
- [OEIS A000793](https://oeis.org/A000793)
-/

@[expose] public section

namespace OeisA357332

/-- Landau's function `g(n)`: the maximum, over partitions of `n`, of the least common multiple of
the parts. -/
def landauG (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Nat.Partition n)).sup fun p => p.parts.lcm

/-- It is conjectured that the $2$-adic valuation of Landau's function `g(n)` tends to infinity. -/
@[category research open, AMS 11]
theorem tendsto_padicValNat_landauG :
    Filter.Tendsto (fun n => padicValNat 2 (landauG n)) Filter.atTop Filter.atTop := by
  sorry

end OeisA357332
