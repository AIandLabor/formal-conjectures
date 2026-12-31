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
# Lowest point of the $n$-Lagrange spectrum

*Reference:* Brandon Dong, Soren Dupont, Evan M. O'Dorney, and W. Theo Waitkus,
*Raney Transducers and the Lowest Point of the $p$-Lagrange spectrum*,
[arXiv:2409.15480](https://arxiv.org/abs/2409.15480) (2024), Conjecture 1.1.

For a positive integer $n$ and an irrational real number $\xi$, the $n$-Lagrange approximability
is defined by
$$\lambda_n(\xi) = \limsup_{\substack{s/t \in \mathbb{Q} \\ s/t \to \xi}}
  \frac{\gcd(t, n)}{t^2 \left|\frac{s}{t} - \xi\right|} \in [0, \infty],$$
where $s/t$ is in lowest terms ($t > 0$, $\gcd(s, t) = 1$), and the $n$-Lagrange spectrum is
$\mathcal{L}_n = \{\lambda_n(\xi) \in \mathbb{R} : \xi \in \mathbb{R} \setminus \mathbb{Q}\}$.
When $n = 1$, this recovers the classical Lagrange spectrum $\mathcal{L}$ with lowest point
$\min \mathcal{L} = \sqrt{5}$.

Dong, Dupont, O'Dorney, and Waitkus verify for all primes $p < 2000$ that $\min \mathcal{L}_p$
is an isolated point of $\mathcal{L}_p$ and is the irrational square root of a rational number,
and conjecture that this holds for every positive integer $n$.
-/

@[expose] public section

namespace NLagrangeSpectrum

open Filter Topology

/-- The $n$-Lagrange approximability $\lambda_n(\xi) \in [0, \infty]$ of an irrational real
number $\xi$, defined as
$$\lambda_n(\xi) = \limsup_{q \in \mathbb{Q},\, q \to \xi}
  \frac{\gcd(q.\mathrm{den}, n)}{(q.\mathrm{den})^2 |q - \xi|}.$$ -/
noncomputable def nLagrangeApprox (n : ℕ) (ξ : ℝ) : ENNReal :=
  limsup (fun q : ℚ =>
    ENNReal.ofReal ((Nat.gcd q.den n : ℝ) / ((q.den : ℝ) ^ 2 * |(q : ℝ) - ξ|)))
    (comap (Rat.cast : ℚ → ℝ) (𝓝 ξ))

/-- The $n$-Lagrange spectrum $\mathcal{L}_n \subseteq \mathbb{R}$, consisting of all finite
values of $\lambda_n(\xi)$ for irrational $\xi \in \mathbb{R}$. -/
def nLagrangeSpectrum (n : ℕ) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ ∃ ξ : ℝ, Irrational ξ ∧ nLagrangeApprox n ξ = ENNReal.ofReal x}

/--
**Dong–Dupont–O'Dorney–Waitkus Conjecture (2024), Conjecture 1.1:**
For every positive integer $n$, the $n$-Lagrange spectrum $\mathcal{L}_n$ has a least element
$m = \min \mathcal{L}_n$ which is an isolated point of $\mathcal{L}_n$ and is the irrational
square root of a rational number.
-/
@[category research open, AMS 11]
theorem n_lagrange_spectrum_lowest_point (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℝ,
      IsLeast (nLagrangeSpectrum n) m ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ nLagrangeSpectrum n, |x - m| < ε → x = m) ∧
      Irrational m ∧
      ∃ q : ℚ, m ^ 2 = (q : ℝ) := by
  sorry

end NLagrangeSpectrum
