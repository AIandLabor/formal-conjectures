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
# Periodicity of the nim-sequence of Grundy's game

Grundy's game starts with a single heap. A move splits one heap into two nonempty
heaps of different sizes. Under normal play, is the Sprague–Grundy sequence of
Grundy's game eventually periodic?

*Reference:* [Wikipedia, Grundy's game](https://en.wikipedia.org/wiki/Grundy%27s_game)
-/

@[expose] public section

namespace GrundyGamePeriodicity

/-- The least nonnegative integer absent from the list. -/
def mex (values : List ℕ) : ℕ :=
  (List.range (values.length + 1)).findIdx fun k => !(values.contains k)

/-- Nim-values of positions reached by splitting a heap of `n` tokens into two
nonempty heaps of different sizes, using previously computed values `g`. -/
def splitOptions (g : List ℕ) (n : ℕ) : List ℕ :=
  (List.range n).filterMap fun a =>
    let b := n - a
    if 1 ≤ a ∧ a < b then some (g.getD a 0 ^^^ g.getD b 0) else none

/-- The Grundy values `G(0), ..., G(n)` of Grundy's game. -/
def grundyTable : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
      let g := grundyTable n
      g ++ [mex (splitOptions g (n + 1))]

/-- The Sprague–Grundy value `G(n)` of a heap of `n` tokens. -/
def grundy (n : ℕ) : ℕ :=
  (grundyTable n).getD n 0

/-- A sequence is eventually periodic if it is periodic from some point on. -/
def EventuallyPeriodic (G : ℕ → ℕ) : Prop :=
  ∃ p N : ℕ, 0 < p ∧ ∀ n, N ≤ n → G (n + p) = G n

/--
**Grundy's game periodicity.**

Is the Sprague–Grundy sequence of Grundy's game eventually periodic?
-/
@[category research open, question, AMS 5 91]
theorem grundy_game_eventually_periodic :
    EventuallyPeriodic grundy := by
  sorry

/-- Heaps of size at most 2 cannot be split into two nonempty heaps of different sizes. -/
@[category test, AMS 5 91]
theorem grundy_small :
    (List.range 3).map grundy = [0, 0, 0] := by
  decide +kernel

/-- The first ten Grundy values of Grundy's game, indexed from 0. -/
@[category test, AMS 5 91]
theorem grundy_first_ten :
    (List.range 10).map grundy = [0, 0, 0, 1, 0, 2, 1, 0, 2, 1] := by
  decide +kernel

/-- A heap of size 3 splits only as 1 + 2, so its Grundy value is 1. -/
@[category test, AMS 5 91]
theorem grundy_three : grundy 3 = 1 := by
  decide +kernel

end GrundyGamePeriodicity
