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
# OEIS A328882

The sequence $a(n) = n - 2^{s(n)}$, where $s(n)$ is the sum of the digits of $n$ in base 10.
This sequence is a map from $\mathbb{N}$ to $\mathbb{Z}$. It is not known whether this
map is surjective.

*References:*
- [OEIS A328882](https://oeis.org/A328882)
-/

@[expose] public section

namespace OeisA328882

/-- The sum of the digits of $n$ in base 10. -/
def digitSum (n : Nat) : Nat := (Nat.digits 10 n).sum

/-- 
Conjecture that the map $f(n) = n - 2^{s(n)}$ is surjective onto the integers.
For every integer $m$, there exists a natural number $n$ such that $n - 2^{s(n)} = m$.
-/
@[category research open, AMS 11]
theorem onto_digit_power : ∀ m : Int, ∃ n : Nat, (n : Int) - (2 : Int) ^ (digitSum n) = m := by
  sorry

end OeisA328882
