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
# Vu's Conjecture on Chromatic Number and Maximum Codegree

*Reference:*
- Van H. Vu, *A general upper bound on the list chromatic number of locally sparse graphs*,
  Combinatorics, Probability and Computing **11** (2002), 103–111.
- Linda Cook, Ross J. Kang, Eileen Robinson, and Gabriëlle Zwaneveld,
  *Vu's conjecture holds for claw-free graphs*, arXiv:2510.15553 (2025/2026), Conjecture 1.1.

Given a finite simple graph $G$, let $\Delta(G)$ denote its maximum degree and let
$\Delta_2(G) = \max_{u \ne v} |N_G(u) \cap N_G(v)|$ denote its *maximum codegree* (the maximum
number of common neighbors of two distinct vertices).

Vu (2002) conjectured that for all fixed $\varepsilon_1, \varepsilon_2 > 0$, whenever
$\Delta(G)$ is sufficiently large and $\Delta_2(G) \ge \varepsilon_1 \Delta(G)$, the
chromatic number $\chi(G)$ — and indeed the list chromatic number $\chi_\ell(G)$ — satisfies
$\chi(G) \le (1 + \varepsilon_2) \Delta_2(G)$.
-/

@[expose] public section

namespace VuCodegreeColoring

/-- The *codegree* of two vertices $u, v$ in a finite simple graph $G$: the number of their
common neighbors $|N_G(u) \cap N_G(v)|$. -/
def codegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w).card

/-- The *maximum codegree* $\Delta_2(G) = \max_{u \ne v} |N_G(u) \cap N_G(v)|$ of a finite
simple graph $G$ (defined as $0$ if $|V| \le 1$). -/
def maxCodegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ.offDiag).image fun p => codegree G p.1 p.2).max.getD 0

/-- A graph $G$ is *$k$-choosable* (or *$k$-list-colorable*) if for every assignment of lists
$L(v) \subseteq \mathbb{N}$ of size at least $k$ to the vertices of $G$, there is a proper
coloring $c$ of $G$ with $c(v) \in L(v)$ for every vertex $v$. -/
def IsListColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v : V, k ≤ (L v).card) →
    ∃ c : V → ℕ, (∀ v : V, c v ∈ L v) ∧ ∀ u v : V, G.Adj u v → c u ≠ c v

/--
**Vu's Conjecture — Chromatic Number Version** (Vu 2002; Conjecture 1.1 of Cook–Kang–Robinson–Zwaneveld,
arXiv:2510.15553).
For every $\varepsilon_1, \varepsilon_2 > 0$, there exists $\Delta_0 \in \mathbb{N}$ such that
every finite simple graph $G$ with $\Delta(G) \ge \Delta_0$ and
$\Delta_2(G) \ge \varepsilon_1 \Delta(G)$ satisfies $\chi(G) \le (1 + \varepsilon_2) \Delta_2(G)$.
-/
@[category research open, AMS 5]
theorem vu_codegree_chromatic_conjecture (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ Δ₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree →
      ε₁ * (G.maxDegree : ℝ) ≤ (maxCodegree G : ℝ) →
      ∃ k : ℕ, (k : ℝ) ≤ (1 + ε₂) * (maxCodegree G : ℝ) ∧ G.Colorable k := by
  sorry

/--
**Vu's Conjecture — List Chromatic Number Version** (Vu 2002).
For every $\varepsilon_1, \varepsilon_2 > 0$, there exists $\Delta_0 \in \mathbb{N}$ such that
every finite simple graph $G$ with $\Delta(G) \ge \Delta_0$ and
$\Delta_2(G) \ge \varepsilon_1 \Delta(G)$ satisfies
$\chi_\ell(G) \le (1 + \varepsilon_2) \Delta_2(G)$.
-/
@[category research open, AMS 5]
theorem vu_codegree_list_chromatic_conjecture (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ Δ₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree →
      ε₁ * (G.maxDegree : ℝ) ≤ (maxCodegree G : ℝ) →
      ∃ k : ℕ, (k : ℝ) ≤ (1 + ε₂) * (maxCodegree G : ℝ) ∧ IsListColorable G k := by
  sorry

end VuCodegreeColoring
