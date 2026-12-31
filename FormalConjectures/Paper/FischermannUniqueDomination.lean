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
# Fischermann–Rautenbach–Volkmann Conjecture on Unique Minimum Dominating Sets

*Reference:*
- Miranca Fischermann, Dieter Rautenbach, and Lutz Volkmann,
  *Maximum graphs with a unique minimum dominating set*,
  Discrete Mathematics **260** (2003), 197–203.
- Michael Fraboni and Nathan Shank,
  *Maximum graphs with unique minimum dominating set of size two*,
  Australasian Journal of Combinatorics **46** (2010), 91–99.
- Garrison Koch and Darren Narayan,
  *Maximal bipartite graphs with a unique minimum dominating set*,
  arXiv:2511.01719 (2025).

Let $m(n, \gamma)$ be the maximum number of edges of a finite simple graph $G$ of order $n$
without isolated vertices that has a unique minimum dominating set of cardinality $\gamma$.
Fischermann, Rautenbach, and Volkmann (2003) constructed extremal graphs showing
$m(n, \gamma) \ge \binom{n - \gamma}{2} - \gamma(\gamma - 2)$ for $\gamma \ge 2$ and
$n \ge 3\gamma$, proved equality when $n = 3\gamma$, and conjectured that equality holds
in general. Fraboni and Shank (2010) proved the conjecture for $\gamma = 2$; it remains open
for $\gamma \ge 3$.
-/

@[expose] public section

namespace FischermannUniqueDomination

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset $D \subseteq V$ is a *dominating set* of a simple graph $G$ if every vertex of $G$
is either in $D$ or adjacent to a vertex in $D$. -/
def IsDominatingSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v : V, v ∈ D ∨ ∃ u ∈ D, G.Adj v u

/-- A subset $D \subseteq V$ is a *minimum dominating set* of $G$ if it is a dominating set of
minimum cardinality among all dominating sets of $G$. -/
def IsMinDominatingSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  IsDominatingSet G D ∧ ∀ D' : Finset V, IsDominatingSet G D' → D.card ≤ D'.card

/-- A simple graph $G$ has a *unique minimum dominating set of cardinality $\gamma$* if there is a
unique minimum dominating set $D$ of $G$, and $|D| = \gamma$. -/
def HasUniqueMinDominatingSet (G : SimpleGraph V) (γ : ℕ) : Prop :=
  ∃ D : Finset V, IsMinDominatingSet G D ∧ D.card = γ ∧
    ∀ D' : Finset V, IsMinDominatingSet G D' → D' = D

/--
**Fischermann–Rautenbach–Volkmann Conjecture (2003).**
If $G$ is a finite simple graph of order $n$ without isolated vertices having a unique minimum
dominating set of cardinality $\gamma \ge 2$ (with $n \ge 3\gamma$), then
$$|E(G)| \le \binom{n - \gamma}{2} - \gamma(\gamma - 2).$$
-/
@[category research open, AMS 5]
theorem fischermann_rautenbach_volkmann_unique_domination
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℕ)
    (hno_iso : ∀ v : V, ∃ u : V, G.Adj v u)
    (huniq : HasUniqueMinDominatingSet G γ)
    (hγ : 2 ≤ γ)
    (hn : 3 * γ ≤ Fintype.card V) :
    G.edgeFinset.card ≤ (Fintype.card V - γ).choose 2 - γ * (γ - 2) := by
  sorry

end FischermannUniqueDomination
