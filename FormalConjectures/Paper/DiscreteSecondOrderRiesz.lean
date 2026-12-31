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
# Bañuelos–Kim Conjecture on Sharp $\ell^p$ Norms of Discrete Second-Order Riesz Transforms

*References:*
- Rodrigo Bañuelos and Daesung Kim, *Discrete analogues of second-order Riesz transforms*,
  arXiv:2504.18739 (2025/2026), Conjecture 1.4 (equations (1.22) and (1.23)).
-/

@[expose] public section

namespace DiscreteSecondOrderRiesz

/-- The normalization constant $c_d = \pi^{-d/2} \Gamma\!\left(\frac{d+2}{2}\right)$ for the
second-order Riesz transform kernels in $\mathbb{R}^d$. -/
noncomputable def rieszConst (d : ℕ) : ℝ :=
  Real.pi ^ (-(d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 2) / 2)

/-- The squared Euclidean norm $\|m\|_2^2 = \sum_{i} m_i^2$ of a lattice point $m \in \mathbb{Z}^d$. -/
def sqNorm {d : ℕ} (m : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, ((m i : ℝ) ^ 2)

/-- The discrete off-diagonal second-order Riesz kernel
$K_{\mathrm{dis}}^{(jk)}(m) = c_d \frac{m_j m_k}{\|m\|_2^{d+2}} \mathbf{1}_{m \neq 0}$
on $\mathbb{Z}^d$ (equations (1.2) and (1.14) of Bañuelos–Kim). -/
noncomputable def rieszOffDiagKernel {d : ℕ} (j k : Fin d) (m : Fin d → ℤ) : ℝ :=
  if m = 0 then 0
  else rieszConst d * ((m j : ℝ) * (m k : ℝ)) / (sqNorm m) ^ (((d : ℝ) + 2) / 2)

/-- The discrete diagonal-difference second-order Riesz kernel
$K_{\mathrm{dis}}^{(jj)}(m) - K_{\mathrm{dis}}^{(kk)}(m) = c_d \frac{m_j^2 - m_k^2}{\|m\|_2^{d+2}} \mathbf{1}_{m \neq 0}$
on $\mathbb{Z}^d$. -/
noncomputable def rieszDiagDiffKernel {d : ℕ} (j k : Fin d) (m : Fin d → ℤ) : ℝ :=
  if m = 0 then 0
  else rieszConst d * (((m j : ℝ) ^ 2 - (m k : ℝ) ^ 2)) / (sqNorm m) ^ (((d : ℝ) + 2) / 2)

/-- Discrete convolution $(T_K f)(n) = \sum_{m \in \mathbb{Z}^d} K(n - m) f(m)$ for a finitely
supported function $f : \mathbb{Z}^d \to \mathbb{R}$. -/
noncomputable def discreteConv {d : ℕ} (K : (Fin d → ℤ) → ℝ)
    (f : (Fin d → ℤ) →₀ ℝ) (n : Fin d → ℤ) : ℝ :=
  f.sum fun m v => K (n - m) * v

/-- The $\ell^p(\mathbb{Z}^d)$ norm $(\sum_{n \in \mathbb{Z}^d} |g(n)|^p)^{1/p}$ (using `tsum`). -/
noncomputable def lpNorm {d : ℕ} (p : ℝ) (g : (Fin d → ℤ) → ℝ) : ℝ :=
  (∑' n : Fin d → ℤ, |g n| ^ p) ^ (1 / p)

/-- The $\ell^p(\mathbb{Z}^d) \to \ell^p(\mathbb{Z}^d)$ operator norm of discrete convolution
by a kernel $K$, defined as the supremum of $\|T_K f\|_{\ell^p} / \|f\|_{\ell^p}$ over all
nonzero finitely supported functions $f : \mathbb{Z}^d \to \mathbb{R}$. -/
noncomputable def discreteOpNorm {d : ℕ} (p : ℝ) (K : (Fin d → ℤ) → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ f : (Fin d → ℤ) →₀ ℝ, f ≠ 0 ∧
    r = lpNorm p (discreteConv K f) / lpNorm p f }

/-- The conjugate-max exponent $p^* = \max(p, p / (p - 1))$ for $1 < p < \infty$. -/
noncomputable def pStar (p : ℝ) : ℝ :=
  max p (p / (p - 1))

/--
**Bañuelos–Kim Conjecture 1.4 (off-diagonal part, eq. (1.22))** (arXiv:2504.18739):
For every dimension $d \ge 2$, every $1 < p < \infty$, and distinct coordinates $j \neq k$,
the sharp $\ell^p(\mathbb{Z}^d) \to \ell^p(\mathbb{Z}^d)$ operator norm of $2 R_{\mathrm{dis}}^{(jk)}$
agrees with the classical $L^p(\mathbb{R}^d)$ norm $p^* - 1$:
$$\|2 R_{\mathrm{dis}}^{(jk)}\|_{\ell^p(\mathbb{Z}^d) \to \ell^p(\mathbb{Z}^d)} = p^* - 1.$$
-/
@[category research open, AMS 42 60]
theorem discrete_riesz_off_diag_norm (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : 1 < p)
    (j k : Fin d) (hjk : j ≠ k) :
    discreteOpNorm p (fun m => 2 * rieszOffDiagKernel j k m) = pStar p - 1 := by
  sorry

/--
**Bañuelos–Kim Conjecture 1.4 (diagonal-difference part, eq. (1.23))** (arXiv:2504.18739):
For every dimension $d \ge 2$, every $1 < p < \infty$, and distinct coordinates $j \neq k$,
the sharp $\ell^p(\mathbb{Z}^d) \to \ell^p(\mathbb{Z}^d)$ operator norm of
$R_{\mathrm{dis}}^{(jj)} - R_{\mathrm{dis}}^{(kk)}$ agrees with the classical $L^p(\mathbb{R}^d)$
norm $p^* - 1$:
$$\|R_{\mathrm{dis}}^{(jj)} - R_{\mathrm{dis}}^{(kk)}\|_{\ell^p(\mathbb{Z}^d) \to \ell^p(\mathbb{Z}^d)} = p^* - 1.$$
-/
@[category research open, AMS 42 60]
theorem discrete_riesz_diag_diff_norm (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : 1 < p)
    (j k : Fin d) (hjk : j ≠ k) :
    discreteOpNorm p (rieszDiagDiffKernel j k) = pStar p - 1 := by
  sorry

end DiscreteSecondOrderRiesz
