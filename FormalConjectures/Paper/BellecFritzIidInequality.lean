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
# Bellec–Fritz Conjecture on Maximizing $\mathbb{P}[X_1 + X_2 + X_3 < 2 X_4]$ for Nonnegative i.i.d. Random Variables

*References:*
- Pierre C. Bellec and Tobias Fritz, *On maximizing the probability of a linear inequality between
  iid random variables*, arXiv:2412.15179 (2024/2025), Proposition 4.1 and Section 5
  ("The lower bound conjecture").
-/

@[expose] public section

namespace BellecFritzIidInequality

open MeasureTheory

/--
**Bellec–Fritz Lower Bound Conjecture** (arXiv:2412.15179, Section 5):
Over all Borel probability measures $\mu$ on $\mathbb{R}$ supported on $[0, \infty)$ (i.e.,
$\mu((-\infty, 0)) = 0$), the supremum of the probability that four i.i.d. samples
$X_1, X_2, X_3, X_4 \sim \mu$ satisfy $X_1 + X_2 + X_3 < 2 X_4$ is equal to the lower bound of
Proposition 4.1:
$$\sup_{\mu} \mathbb{P}_{\mu^{\otimes 4}}[X_1 + X_2 + X_3 < 2 X_4]
  = \sup_{p \in (0, 1)} \frac{p (2 - p)}{1 + p + p^2 + p^3} \approx 0.400695.$$
-/
@[category research open, AMS 60]
theorem bellec_fritz_iid_linear_inequality :
    sSup { r : ℝ | ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      μ (Set.Iio 0) = 0 ∧
      r = (Measure.pi fun _ : Fin 4 => μ).real
        { x : Fin 4 → ℝ | x 0 + x 1 + x 2 < 2 * x 3 } } =
    sSup { y : ℝ | ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      y = p * (2 - p) / (1 + p + p ^ 2 + p ^ 3) } := by
  sorry

end BellecFritzIidInequality
