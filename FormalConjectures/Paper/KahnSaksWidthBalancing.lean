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
# Kahn–Saks Width-Balancing Conjecture for Linear Extensions of Posets

*Reference:*
- Jeff Kahn and Michael Saks, *Balancing poset extensions*, Order **1** (1984), 113–126.
- arXiv:2510.26134 (2025), *Variance vs. range for linear extensions, and balancing extensions in
  posets of bounded width*.

For a finite partially ordered set $P$, a *linear extension* is an order-preserving bijection
$e : P \to \{0, 1, \dots, |P| - 1\}$. Write $\mathbb{P}(x \prec y)$ for the fraction of
linear extensions $e$ of $P$ satisfying $e(x) < e(y)$.

Beyond the celebrated $1/3$–$2/3$ conjecture, Kahn and Saks (1984) conjectured that as the width
of $P$ (the maximum size of an antichain in $P$) tends to infinity, $P$ must contain arbitrarily
balanced pairs: for every $\varepsilon > 0$, there exists $W \in \mathbb{N}$ such that every
finite poset $P$ of width at least $W$ has distinct elements $x, y \in P$ with
$$\left|\mathbb{P}(x \prec y) - \frac{1}{2}\right| < \varepsilon.$$
-/

@[expose] public section

namespace KahnSaksWidthBalancing

/-- The finite set of all linear extensions of a finite poset $P$, represented as
order-preserving bijections $e : P \simeq \operatorname{Fin} |P|$. -/
noncomputable def linearExtensions (P : Type*) [Fintype P] [PartialOrder P] :
    Finset (P ≃ Fin (Fintype.card P)) := by
  classical
  exact Finset.univ.filter fun e => ∀ x y : P, x ≤ y → e x ≤ e y

/-- The probability $\mathbb{P}(x \prec y)$ that $x$ precedes $y$ in a uniformly random linear
extension of a finite poset $P$. -/
noncomputable def precedenceProb {P : Type*} [Fintype P] [PartialOrder P] (x y : P) : ℝ := by
  classical
  exact (((linearExtensions P).filter fun e => e x < e y).card : ℝ) /
    ((linearExtensions P).card : ℝ)

/--
**Kahn–Saks Width-Balancing Conjecture (1984).**
For every $\varepsilon > 0$, there exists $W \in \mathbb{N}$ such that every finite poset $P$
containing an antichain of size at least $W$ has distinct elements $x, y \in P$ satisfying
$|\mathbb{P}(x \prec y) - 1/2| < \varepsilon$ over uniformly random linear extensions of $P$.
-/
@[category research open, AMS 6]
theorem kahn_saks_width_balancing_conjecture :
    ∀ ε : ℝ, 0 < ε →
      ∃ W : ℕ, ∀ (P : Type) [Fintype P] [PartialOrder P],
        (∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ W ≤ A.card) →
        ∃ x y : P, x ≠ y ∧ |precedenceProb x y - 1 / 2| < ε := by
  sorry

end KahnSaksWidthBalancing
