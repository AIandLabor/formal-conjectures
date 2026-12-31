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
# Quartic rationally derived polynomials

Call a polynomial rationally derived if all roots of the polynomial and of its nonzero
derivatives are rational.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/quartic_rationally_derived_polynomials).
-/

@[expose] public section

namespace QuarticRationallyDerived

/-- Every complex root of `p` is rational. The zero polynomial is excluded by requiring a root set
that is not everything, which follows if `p` is nonzero. -/
def AllRootsRational (p : Polynomial ℚ) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, Polynomial.aeval z p = 0 → ∃ q : ℚ, z = q

/-- A polynomial is rationally derived if it and all of its nonzero derivatives have only rational roots. -/
def RationallyDerived (p : Polynomial ℚ) : Prop :=
  ∀ k : ℕ, Polynomial.derivative^[k] p ≠ 0 → AllRootsRational (Polynomial.derivative^[k] p)

/--
**Quartic rationally derived polynomials.**

There does not exist a quartic rationally derived polynomial with four distinct roots.
-/
@[category research open, AMS 11 12]
theorem quartic_rationally_derived :
    ¬ ∃ p : Polynomial ℚ, p.natDegree = 4 ∧ RationallyDerived p ∧
      ∃ r : Fin 4 → ℚ, Function.Injective r ∧ ∀ i, p.eval (r i) = 0 := by
  sorry

/-- The zero polynomial is not regarded as having only rational roots. -/
@[category test, AMS 12]
theorem zero_not_all_roots_rational : ¬ AllRootsRational (0 : Polynomial ℚ) := by
  intro h
  exact h.1 rfl

/-- A nonzero constant polynomial has no roots, so all of its roots are rational. -/
@[category test, AMS 12]
theorem constant_all_roots_rational : AllRootsRational (1 : Polynomial ℚ) := by
  constructor
  · simp
  · intro z hz
    simp at hz

/-- The polynomial `X` has the rational root `0`. -/
@[category test, AMS 12]
theorem X_root_zero : (Polynomial.X : Polynomial ℚ).eval 0 = 0 := by
  simp

end QuarticRationallyDerived
