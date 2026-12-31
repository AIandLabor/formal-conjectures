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
# Zhi-Wei Sun's Legendre Symbol Determinant Conjecture 3.4

*Reference:* Zhi-Wei Sun, *Problems and results on determinants involving Legendre symbols*,
arXiv:2405.03626 (2024), Conjecture 3.4 (Equation 3.10).

For any prime $p \ge 7$ with $p \equiv 3 \pmod{4}$ and any integer $x$,
$$\det\left(x + \left(\frac{j - k}{p}\right)\right)_{0 \le j, k \le (p - 7)/2}
  = \left\lfloor \frac{p - 2}{3} \right\rfloor^2 x.$$
-/

@[expose] public section

namespace SunLegendreDeterminant34

/--
**Zhi-Wei Sun's Conjecture 3.4** (arXiv:2405.03626, Eq. 3.10).
For every prime $p \ge 7$ with $p \equiv 3 \pmod{4}$ and every $x \in \mathbb{Z}$, the
determinant of the $\frac{p - 5}{2} \times \frac{p - 5}{2}$ matrix with entries
$x + \left(\frac{j - k}{p}\right)$ for $0 \le j, k \le (p - 7)/2$ equals
$\lfloor (p - 2) / 3 \rfloor^2 x$.
-/
@[category research open, AMS 11 15]
theorem sun_legendre_determinant_3_4
    (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3) (x : ℤ) :
    (Matrix.of fun (j k : Fin ((p - 7) / 2 + 1)) =>
      x + (legendreSym p ((j : ℤ) - (k : ℤ)) : ℤ)).det =
    (((p - 2) / 3 : ℕ) : ℤ) ^ 2 * x := by
  sorry

end SunLegendreDeterminant34
