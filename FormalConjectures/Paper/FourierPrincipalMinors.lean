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
# Principal Minors of Discrete Fourier Transform Matrices

*Reference:* Andrei Caragea and Dae Gwan Lee, *On the principal minors of Fourier matrices*,
arXiv:2409.09793 (2024).

For the $N \times N$ discrete Fourier transform (DFT) matrix
$\mathcal{F}_N = \left(e^{-2\pi i j k / N}\right)_{0 \le j, k < N}$,
Chebotarev's theorem asserts that every minor (principal or not) of $\mathcal{F}_N$ is nonzero
when $N$ is prime. For composite $N$, $\mathcal{F}_N$ always has vanishing non-principal minors;
Caragea and Lee (2024) proved that if $N \ge 4$ is not square-free, then $\mathcal{F}_N$ has
vanishing principal minors of all sizes, whereas if $N \ge 4$ is square-free, every $2 \times 2$
and $3 \times 3$ principal minor of $\mathcal{F}_N$ is nonzero. They conjectured that for every
square-free $N$, *all* principal minors of $\mathcal{F}_N$ are nonzero.
-/

@[expose] public section

namespace FourierPrincipalMinors

/-- The unnormalized $N \times N$ discrete Fourier transform matrix
$\mathcal{F}_N = (e^{-2\pi i j k / N})_{0 \le j, k < N}$.
(Scaling by $N^{-1/2}$ does not affect whether any minor vanishes.) -/
noncomputable def fourierMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k =>
    Complex.exp (-2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (N : ℂ))

/--
**Caragea–Lee Conjecture** (arXiv:2409.09793).
If $N$ is a square-free positive integer, then every principal minor of the $N \times N$
discrete Fourier transform matrix $\mathcal{F}_N$ is nonzero.
-/
@[category research open, AMS 15 42]
theorem caragea_lee_fourier_principal_minors (N : ℕ) (hN : Squarefree N) (S : Finset (Fin N)) :
    ((fourierMatrix N).submatrix (fun i : S => i.val) (fun j : S => j.val)).det ≠ 0 := by
  sorry

end FourierPrincipalMinors
