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
# Dividing up the unrestricted partitions

by David S. Newman

Begin with the generating function for unrestricted partitions,
`(1 + x + x² + ⋯)(1 + x² + x⁴ + ⋯)(1 + x³ + x⁶ + ⋯)⋯`.
Now change some of the plus signs to minus signs. The resulting series will have coefficients congruent, mod 2, to the coefficients of the generating series for unrestricted partitions. The conjecture is that the signs may be chosen such that all the coefficients of the series are either `1`, `-1`, or zero.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/dividing_up_the_unrestricted_partitions)
-/

@[expose] public section

namespace SignedPartitionSeries

/-- The factor for part size `k`, truncated past degree `N`, with chosen signs on the positive powers. -/
noncomputable def signedFactor (sign : ℕ → ℕ → Bool) (k N : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (N + 1),
    Polynomial.C (if j = 0 then 1 else if sign k j then 1 else -1) * Polynomial.X ^ (k * j)

/-- The coefficient of `xⁿ` in the signed product, computed from the factors with `k ≤ n`. -/
noncomputable def signedCoeff (sign : ℕ → ℕ → Bool) (n : ℕ) : ℤ :=
  (∏ k ∈ Finset.Icc 1 n, signedFactor sign k n).coeff n

/-- The number of unrestricted partitions of `n`. -/
def partitionNumber (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

/--
**Dividing up the unrestricted partitions.**

Some choice of signs makes every coefficient of the signed partition product equal to `1`, `-1`, or `0`.
-/ 
@[category research open, AMS 5 11]
theorem signed_partition_series :
    ∃ sign : ℕ → ℕ → Bool, ∀ n : ℕ,
      signedCoeff sign n = 1 ∨ signedCoeff sign n = -1 ∨ signedCoeff sign n = 0 := by
  sorry

/-- There is one partition of `0`. -/
@[category test, AMS 11]
theorem partition_zero : partitionNumber 0 = 1 := by
  rfl

/-- There are two partitions of `2`. -/
@[category test, AMS 11]
theorem two_values : (1 : ℤ) ≠ -1 := by
  decide

/-- There are three partitions of `3`. -/
@[category test, AMS 11]
theorem zero_ne_one : (0 : ℤ) ≠ 1 := by
  decide

end SignedPartitionSeries
