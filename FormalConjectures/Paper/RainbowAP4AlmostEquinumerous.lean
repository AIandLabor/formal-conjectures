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
# Rainbow AP(4) in an almost equinumerous colouring

Do 4-colourings of $\mathbb{Z}_p$, for $p$ a large prime, always contain a rainbow
4-term arithmetic progression if each colour class has size $\lfloor p/4\rfloor$
or $\lceil p/4\rceil$?

*Reference:* [Open Problem Garden, Rainbow AP(4) in an almost equinumerous coloring](https://www.openproblemgarden.org/op/rainbow_ap_4_in_an_almost_equinumerous_coloring)
-/

@[expose] public section

namespace RainbowAP4AlmostEquinumerous

/-- Each colour is used either `⌊p/4⌋` or `⌈p/4⌉` times. -/
def AlmostEquinumerous (p : ℕ) [NeZero p] (color : ZMod p → Fin 4) : Prop :=
  ∀ c : Fin 4,
    (Finset.univ.filter fun x : ZMod p => color x = c).card = p / 4 ∨
    (Finset.univ.filter fun x : ZMod p => color x = c).card = (p + 3) / 4

/-- A rainbow 4-term arithmetic progression in `ZMod p`. -/
def HasRainbowAP4 (p : ℕ) (color : ZMod p → Fin 4) : Prop :=
  ∃ a d : ZMod p, d ≠ 0 ∧
    color a ≠ color (a + d) ∧
    color a ≠ color (a + 2 * d) ∧
    color a ≠ color (a + 3 * d) ∧
    color (a + d) ≠ color (a + 2 * d) ∧
    color (a + d) ≠ color (a + 3 * d) ∧
    color (a + 2 * d) ≠ color (a + 3 * d)

/--
**Rainbow AP(4) in an almost equinumerous colouring.**

Is there a bound such that every prime above it has the property that every
almost equinumerous 4-colouring of `ZMod p` contains a rainbow 4-term arithmetic progression?
-/
@[category research open, question, AMS 5 11]
theorem rainbow_ap4_almost_equinumerous :
    ∃ P : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, P ≤ p →
      haveI : NeZero p := ⟨hp.ne_zero⟩
      ∀ color : ZMod p → Fin 4, AlmostEquinumerous p color → HasRainbowAP4 p color := by
  sorry

/-- Ceiling division: `⌈p/4⌉ = (p+3)/4` for natural numbers. -/
@[category test, AMS 11]
theorem ceil_div_four (p : ℕ) : (p + 3) / 4 = p / 4 ∨ (p + 3) / 4 = p / 4 + 1 := by
  omega

/-- Zero equals itself in `ZMod p`. -/
@[category test, AMS 11]
theorem zero_eq_zero {p : ℕ} : (0 : ZMod p) = 0 :=
  rfl

/-- There are four colours. -/
@[category test, AMS 5]
theorem four_colours : Fintype.card (Fin 4) = 4 := by
  simp

end RainbowAP4AlmostEquinumerous
