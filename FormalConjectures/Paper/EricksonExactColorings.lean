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
# Erickson's Conjecture on Exact Colorings of Complete Countably Infinite Graphs

For integers $c \ge m \ge 1$, let $P(c, m)$ be the statement that for every exact $c$-coloring
of the edges of the complete countably infinite graph $K_{\mathbb{N}}$ (that is, a coloring
using $c$ colors in which every color appears on at least one edge), there exists an infinite
subset $S \subseteq \mathbb{N}$ whose induced complete subgraph is *exactly* $m$-colored.

Erickson (1994) conjectured that $P(c, m)$ holds if and only if $m = 1$, $m = 2$, or $m = c$.
The cases $m = c$ (trivial), $m = 1$ (infinite Ramsey theorem), and $m = 2$ (Erickson 1994)
all hold. Stacey and Weidl (1999) showed that for each $m \ge 3$ there exists $C(m)$ such that
$P(c, m)$ is false for all $c \ge C(m)$, and Ranđelović (2025) proved the conjecture for all
sufficiently large $m$, leaving finitely many pairs $(c, m)$ open.

*References:*
* [Er94] M. Erickson, "A Conjecture Concerning Ramsey's Theorem," *Discrete Mathematics* 126
  (1994), pp. 395–398.
* [SW99] A. Stacey and P. Weidl, "The Existence of Exactly $m$-Coloured Complete Subgraphs,"
  *J. Combin. Theory Ser. B* 75 (1999), pp. 1–18.
* [Ra25] Ž. Ranđelović, "Exactly Colored Complete Subgraphs of Infinite Graphs,"
  [arXiv:2512.04233](https://arxiv.org/abs/2512.04233) (2025).
* [Open Problem Garden](https://www.openproblemgarden.org/op/exact_colorings_of_graphs)
-/

@[expose] public section

namespace EricksonExactColorings

open Sym2

/-- The set of colors used by an edge coloring `f` of $K_{\mathbb{N}}$ on edges with both
endpoints in `S`. -/
def usedColors {c : ℕ} (f : Sym2 ℕ → Fin c) (S : Set ℕ) : Set (Fin c) :=
  {k | ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ f s(u, v) = k}

/-- An edge coloring `f : Sym2 ℕ → Fin c` is an *exact $c$-coloring* if every color in `Fin c`
is attained on at least one non-diagonal edge of $K_{\mathbb{N}}$. -/
def IsExactColoring {c : ℕ} (f : Sym2 ℕ → Fin c) : Prop :=
  usedColors f Set.univ = Set.univ

/-- The Erickson property $P(c, m)$: every exact $c$-coloring of $K_{\mathbb{N}}$ admits an
infinite subset $S \subseteq \mathbb{N}$ whose induced complete subgraph uses exactly $m$
colors. -/
def EricksonProperty (c m : ℕ) : Prop :=
  ∀ f : Sym2 ℕ → Fin c, IsExactColoring f → ∃ S : Set ℕ, S.Infinite ∧ (usedColors f S).ncard = m

/-- Monotonicity of `usedColors` with respect to the vertex subset `S`. -/
@[category test, AMS 5]
lemma usedColors_mono {c : ℕ} {f : Sym2 ℕ → Fin c} {S T : Set ℕ} (h : S ⊆ T) :
    usedColors f S ⊆ usedColors f T := by
  rintro k ⟨u, hu, v, hv, hne, hf⟩
  exact ⟨u, h hu, v, h hv, hne, hf⟩

/-- No colors are used on the empty vertex set. -/
@[category test, AMS 5]
lemma usedColors_empty {c : ℕ} {f : Sym2 ℕ → Fin c} :
    usedColors f ∅ = ∅ := by
  simp [usedColors]

/-- No colors are used on a singleton vertex set. -/
@[category test, AMS 5]
lemma usedColors_singleton {c : ℕ} {f : Sym2 ℕ → Fin c} {u : ℕ} :
    usedColors f {u} = ∅ := by
  ext k
  simp [usedColors]

/-- The Erickson property $P(c, c)$ holds trivially by taking $S = \mathbb{N}$. -/
@[category test, AMS 5]
lemma ericksonProperty_self (c : ℕ) :
    EricksonProperty c c := by
  intro f hf
  refine ⟨Set.univ, Set.infinite_univ, ?_⟩
  rw [hf, Set.ncard_univ]
  exact Nat.card_fin c

/-- For $c = 1$, an infinite subset always uses at least one color, so $P(1, 0)$ is false. -/
@[category test, AMS 5]
lemma not_ericksonProperty_one_zero :
    ¬ EricksonProperty 1 0 := by
  intro h
  have hex : IsExactColoring (fun _ : Sym2 ℕ => (0 : Fin 1)) := by
    ext k
    simp only [usedColors, Set.mem_univ, iff_true]
    exact ⟨0, trivial, 1, trivial, Nat.zero_ne_one, Subsingleton.elim _ _⟩
  rcases h (fun _ => 0) hex with ⟨S, hSinf, hcard⟩
  rcases hSinf.nonempty with ⟨u, hu⟩
  rcases (hSinf.sdiff (Set.finite_singleton u)).nonempty with ⟨v, hv, hvu⟩
  have hne : (usedColors (fun _ : Sym2 ℕ => (0 : Fin 1)) S).Nonempty :=
    ⟨0, u, hu, v, hv, fun heq => hvu (by simp [heq]), rfl⟩
  have hpos : 0 < (usedColors (fun _ : Sym2 ℕ => (0 : Fin 1)) S).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr hne
  omega

/--
**Erickson's Conjecture (1994).** For all integers $1 \le m \le c$, every exact $c$-coloring of
the edges of the complete countably infinite graph $K_{\mathbb{N}}$ contains an exactly
$m$-colored infinite complete subgraph if and only if $m = 1$, $m = 2$, or $m = c$.
-/
@[category research open, AMS 5]
theorem erickson_exact_colorings_conjecture (c m : ℕ) (hm : 1 ≤ m) (hmc : m ≤ c) :
    EricksonProperty c m ↔ m = 1 ∨ m = 2 ∨ m = c := by
  sorry

end EricksonExactColorings
