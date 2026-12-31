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
# Multicolour Erdős–Hajnal conjecture

For every fixed `k ≥ 2` and fixed colouring of the edges of `K_k` with `m` colours,
there exists `ε > 0` such that every colouring of the edges of `K_n` contains either
`k` vertices whose edges are coloured according to the fixed colouring, or `n^ε`
vertices whose edges are coloured with at most `m - 1` colours.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/multicolour_erdos_hajnal_conjecture).
-/

@[expose] public section

namespace MulticolourErdosHajnal

/-- An edge colouring of the complete graph on `V` by colours in `C`. -/
abbrev EdgeColouring (V C : Type*) := V → V → C

/-- The colouring is symmetric, as an edge colouring of an undirected graph. -/
def SymmetricColouring {V C : Type*} (c : EdgeColouring V C) : Prop :=
  ∀ u v, c u v = c v u

/-- `S` uses at most `m - 1` colours on its edges. -/
def UsesFewColours {V C : Type*} (c : EdgeColouring V C) (S : Finset V) (m : ℕ) : Prop :=
  ∃ used : Finset C, used.card + 1 ≤ m ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v ∈ used

/-- `f` embeds the pattern colouring `χ` into the host colouring `c`. -/
def ContainsPattern {k : ℕ} {V C : Type*} (χ : EdgeColouring (Fin k) C)
    (c : EdgeColouring V C) : Prop :=
  ∃ f : Fin k → V, Function.Injective f ∧
    ∀ i j, i ≠ j → c (f i) (f j) = χ i j

/--
**Multicolour Erdős–Hajnal conjecture.**

For every `k ≥ 2` and every symmetric colouring of the edges of `K_k` with `m` colours,
there is `ε > 0` such that every symmetric edge colouring of `K_n` contains either a copy
of the pattern or a set of at least `n^ε` vertices using at most `m - 1` colours.
-/
@[category research open, AMS 5]
theorem multicolour_erdos_hajnal :
    ∀ k : ℕ, 2 ≤ k →
      ∀ (C : Type) [DecidableEq C] (χ : EdgeColouring (Fin k) C) (m : ℕ),
        SymmetricColouring χ →
        ((Finset.univ.filter (fun ij : Fin k × Fin k => ij.1 ≠ ij.2)).image (fun ij : Fin k × Fin k => χ ij.1 ij.2)).card = m →
        1 ≤ m →
        ∃ ε : ℝ, 0 < ε ∧
          ∀ (n : ℕ) (c : EdgeColouring (Fin n) C),
            SymmetricColouring c →
            ContainsPattern χ c ∨
              ∃ S : Finset (Fin n), (n : ℝ) ^ ε ≤ S.card ∧ UsesFewColours c S m := by
  sorry

/-- A constant colouring is symmetric. -/
@[category test, AMS 5]
theorem constant_symmetric {V C : Type*} (a : C) :
    SymmetricColouring (fun _ _ : V => a) := by
  intro u v
  rfl

/-- The empty set uses at most `m - 1` colours when `1 ≤ m`. -/
@[category test, AMS 5]
theorem empty_uses_few {V C : Type*} (c : EdgeColouring V C) (m : ℕ) (hm : 1 ≤ m) :
    UsesFewColours c ∅ m := by
  refine ⟨∅, ?_, ?_⟩
  · simpa using hm
  · intro u hu
    simp at hu

/-- The identity embeds a pattern into itself. -/
@[category test, AMS 5]
theorem contains_self {k : ℕ} {C : Type*} (χ : EdgeColouring (Fin k) C) :
    ContainsPattern χ χ := by
  exact ⟨id, Function.injective_id, by intro i j h; rfl⟩

end MulticolourErdosHajnal
