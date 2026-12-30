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
# OEIS A208059

Start with `n` and successively subtract each digit of the sequence of values produced so far,
reading decimal digits in order. The digits of a negative value are the negatives of that value's
digits. The sequence A208059 records the number of steps needed to reach the first zero. Sloane
conjectured that for every starting value the process eventually reaches zero.

*References:*
- [OEIS A208059](https://oeis.org/A208059)
-/

@[expose] public section

namespace OeisA208059

/-- The decimal digits of `z`, in order. If `z` is negative, each digit is negated. The value `0`
contributes the single digit `0`. -/
def signedDigits (z : ℤ) : List ℤ :=
  let ds := (Nat.digits 10 z.natAbs).reverse.map fun d => (d : ℤ)
  if z < 0 then ds.map Neg.neg else if z = 0 then [0] else ds

/-- The digit stream obtained by concatenating the signed decimal digits of the values in `vals`. -/
def digitStream (vals : List ℤ) : List ℤ := vals.flatMap signedDigits

/-- One step: subtract the next unused digit of the stream from the latest value, and append the
result. The second component is the number of digits already consumed. -/
def step (s : List ℤ × ℕ) : List ℤ × ℕ :=
  let vals := s.1
  let pos := s.2
  let d := (digitStream vals).getD pos 0
  let cur := vals.getLastD 0
  (vals ++ [cur - d], pos + 1)

/-- The list of values produced from the start `n` after `k` subtraction steps, including `n`. -/
def valuesAfter (n k : ℕ) : List ℤ :=
  (Nat.iterate step k ([(n : ℤ)], 0)).1

/-- Sloane's conjecture: for every starting value `n`, some value produced by the process is `0`. -/
@[category research open, AMS 11]
theorem reaches_zero : ∀ n : ℕ, ∃ k : ℕ, (0 : ℤ) ∈ valuesAfter n k := by
  sorry

end OeisA208059
