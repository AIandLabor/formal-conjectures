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
# TOPP Problem 37: counting polyominoes

How many polyominoes on $n$ squares are there? For fixed polyominoes, Klarner's constant
$\lambda = \lim_{n \to \infty} t(n)^{1/n}$ is the growth constant, and its precise value is open.
The known bounds are $4.0025 < \lambda \le 4.5238$: the lower bound is due to Barequet, Rote
and Shalah, and the upper bound is due to Bui (2026).

*References:*
* [TOPP 37](https://topp.openproblem.net/p37), counting polyominoes.
-/

@[expose] public section

namespace CountingPolyominoes

abbrev Cell := ℤ × ℤ

/-- Two cells share an edge. -/
def EdgeAdjacent (a b : Cell) : Prop :=
  (a.1 = b.1 ∧ (a.2 - b.2 = 1 ∨ b.2 - a.2 = 1)) ∨
  (a.2 = b.2 ∧ (a.1 - b.1 = 1 ∨ b.1 - a.1 = 1))

/-- A finite set of cells is edge-connected. -/
def EdgeConnected (P : Finset Cell) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ EdgeAdjacent x y) a b

/-- Translate a set of cells by `v`. -/
def translate (P : Finset Cell) (v : Cell) : Finset Cell :=
  P.image fun c => (c.1 + v.1, c.2 + v.2)

/-- Fixed polyominoes of order `n`: edge-connected `n`-cell sets, identified up to translation. -/
def IsFixedPolyomino (P : Finset Cell) (n : ℕ) : Prop :=
  P.card = n ∧ EdgeConnected P

open scoped Classical in
/-- Representatives of fixed `n`-ominoes: one translate of each translation class, chosen
so that the lexicographically least cell is the origin. -/
noncomputable def fixedPolyominoes (n : ℕ) : Finset (Finset Cell) :=
  ((Finset.Icc (-(n : ℤ)) n).product (Finset.Icc (-(n : ℤ)) n)).powerset.filter fun P =>
    IsFixedPolyomino P n ∧ (0, 0) ∈ P ∧ ∀ c ∈ P, 0 ≤ c.1 ∧ (c.1 = 0 → 0 ≤ c.2)

/-- The number of fixed polyominoes of order `n`. -/
noncomputable def t (n : ℕ) : ℕ := (fixedPolyominoes n).card

noncomputable def klarner_constant.answer : ℝ := sorry

/--
**TOPP 37.**

What is Klarner's constant, the growth constant of the number of fixed polyominoes?
-/
@[category research open, question value, AMS 5]
theorem klarner_constant :
    Filter.Tendsto (fun n : ℕ => (t n : ℝ) ^ ((1 : ℝ) / n)) Filter.atTop
      (nhds klarner_constant.answer) := by
  sorry

/-- A single cell is edge-connected. -/
@[category test, AMS 5]
theorem singleton_connected (c : Cell) : EdgeConnected {c} := by
  intro a ha b hb
  simp at ha hb
  subst ha; subst hb
  exact Relation.ReflTransGen.refl

/-- Edge adjacency is symmetric. -/
@[category test, AMS 5]
theorem edgeAdjacent_symm {a b : Cell} (h : EdgeAdjacent a b) : EdgeAdjacent b a := by
  rcases h with h | h
  · exact Or.inl ⟨h.1.symm, h.2.symm⟩
  · exact Or.inr ⟨h.1.symm, h.2.symm⟩

/-- The origin is a fixed 1-omino. -/
@[category test, AMS 5]
theorem origin_fixed : IsFixedPolyomino {(0, 0)} 1 := by
  exact ⟨by simp, singleton_connected _⟩

/-- Translation preserves cardinality. -/
@[category test, AMS 5]
theorem translate_card (P : Finset Cell) (v : Cell) : (translate P v).card = P.card := by
  classical
  apply Finset.card_image_of_injective
  intro a b h
  cases a; cases b; cases v
  simp at h
  exact Prod.ext h.1 h.2

end CountingPolyominoes
