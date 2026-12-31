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
# Concavity of mixed van der Waerden numbers

For positive integers $k$ and $\ell$, the mixed van der Waerden number $w(k,\ell)$ is the
least positive integer $n$ such that every red-blue colouring of $\{1,\ldots,n\}$ contains
a red arithmetic progression of length $k$ or a blue arithmetic progression of length $\ell$.

Landman and Robertson conjectured that if $k \ge \ell$, then
$w(k,\ell) \ge w(k+1,\ell-1)$.

*References:*
* [Open Problem Garden, Concavity of van der Waerden numbers](https://openproblemgarden.org/op/concavity_of_van_der_waerden_numbers)
* B. Landman and A. Robertson, *Ramsey Theory on the Integers*, AMS, 2003.
-/

@[expose] public section

open Set

namespace ConcavityVanDerWaerden

/--
The set of $N$ such that every 2-colouring of $\{1,\ldots,N\}$ has a red $k$-term
arithmetic progression or a blue $\ell$-term arithmetic progression.
-/
def mixedGuaranteeSet (k l : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength l ∧ ∀ x ∈ s, coloring x = 1) }

/-- The mixed van der Waerden number $w(k,\ell)$. -/
noncomputable def w (k l : ℕ) : ℕ := sInf (mixedGuaranteeSet k l)

/--
**Concavity of mixed van der Waerden numbers.**

If $k \ge \ell \ge 2$, then $w(k,\ell) \ge w(k+1,\ell-1)$.
The hypothesis $\ell \ge 2$ keeps $\ell-1$ positive, so the right-hand side is an ordinary
mixed van der Waerden number.
-/
@[category research open, AMS 5 11]
theorem concavity_van_der_waerden :
    ∀ k l : ℕ, 2 ≤ l → l ≤ k → w (k + 1) (l - 1) ≤ w k l := by
  sorry

/-- The mixed van der Waerden number is the infimum of its guarantee set. -/
@[category test, AMS 5]
theorem w_eq_sInf (k l : ℕ) : w k l = sInf (mixedGuaranteeSet k l) :=
  rfl

/-- The zero colour is distinct from the colour one. -/
@[category test, AMS 5]
theorem colour_zero_ne_one : (0 : Fin 2) ≠ 1 := by
  decide

/-- The interval from 1 to 1 is nonempty. -/
@[category test, AMS 11]
theorem one_mem_Icc : (1 : ℕ) ∈ Icc 1 1 := by
  simp

end ConcavityVanDerWaerden
