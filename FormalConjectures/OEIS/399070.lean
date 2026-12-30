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
# OEIS A399070

The sequence $a(n) = \lambda(2^n + 1) + 1$, where $\lambda$ is the Carmichael function.
It is conjectured that this sequence is injective, i.e., all values $a(n)$ are pairwise distinct.

*References:*
- [OEIS A399070](https://oeis.org/A399070).
-/

@[expose] public section

namespace OeisA399070

/-- The sequence defined by $a(n) = \lambda(2^n + 1) + 1$ is injective. -/
@[category research open, AMS 11]
theorem a399070_injective : Function.Injective (fun n : ℕ => ArithmeticFunction.carmichael (2^n + 1) + 1) := by
  sorry

end OeisA399070
