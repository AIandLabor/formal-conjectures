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
# Long rainbow arithmetic progressions

For $k \in \mathbb{N}$, let $T_k$ be the least $t$ such that every equinumerous
$t$-colouring of $\{1,\ldots,tn\}$ contains a rainbow $k$-term arithmetic progression,
for every $n$.

A colouring is equinumerous when each colour is used equally often. A progression is
rainbow when its terms have distinct colours.

It is known that $\lfloor k^2/4 \rfloor \le T_k$ and $T_k = O(k^2 \log k)$.
The conjecture is that $T_k = \Theta(k^2)$ for all $k \ge 3$.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/long_rainbow_arithemtic_progressions), Long rainbow arithmetic progressions.
-/

@[expose] public section

namespace LongRainbowArithmeticProgressions

/-- An equinumerous colouring of $\{1,\ldots,t n\}$ by $t$ colours: each colour class has size $n$. -/
def Equinumerous (t n : ℕ) (c : ℕ → Fin t) : Prop :=
  ∀ a : Fin t, ((Finset.Icc 1 (t * n)).filter fun x => c x = a).card = n

/-- A $k$-term arithmetic progression in $\{1,\ldots,N\}$ is rainbow for $c$
when its terms receive distinct colours. -/
def HasRainbowAP (k N : ℕ) {t : ℕ} (c : ℕ → Fin t) : Prop :=
  ∃ a d : ℕ, 0 < d ∧
    (∀ i < k, 1 ≤ a + i * d ∧ a + i * d ≤ N) ∧
    ∀ i < k, ∀ j < k, i ≠ j → c (a + i * d) ≠ c (a + j * d)

/-- $t$ forces a rainbow $k$-term progression in every equinumerous $t$-colouring
of $\{1,\ldots,tn\}$, for every $n$. -/
def Forces (k t : ℕ) : Prop :=
  0 < t ∧ ∀ n : ℕ, 0 < n → ∀ c : ℕ → Fin t, Equinumerous t n c → HasRainbowAP k (t * n) c

/-- The least such number of colours, $T_k$. -/
noncomputable def T (k : ℕ) : ℕ := sInf {t : ℕ | Forces k t}

/--
**Long rainbow arithmetic progressions.**

Is $T_k = \Theta(k^2)$ for every $k \ge 3$?
-/
@[category research open, question, AMS 5]
theorem long_rainbow_arithmetic_progressions :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ k : ℕ, 3 ≤ k → c * (k : ℝ) ^ 2 ≤ T k ∧ (T k : ℝ) ≤ C * (k : ℝ) ^ 2 := by
  sorry

@[category test, AMS 5]
theorem icc_card (n : ℕ) : (Finset.Icc 1 n).card = n := by
  simp

@[category test, AMS 5]
theorem one_pos : 0 < (1 : ℕ) := by decide

@[category test, AMS 5]
theorem square_pos : 0 < (3 : ℝ) ^ 2 := by norm_num

end LongRainbowArithmeticProgressions
