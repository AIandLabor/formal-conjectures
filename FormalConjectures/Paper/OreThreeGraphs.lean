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
# Ore-type conjecture for Hamiltonian Berge cycles in $[3]$-graphs

*Reference:* Yupei Li, Linyuan Lu, and Ruth Luo, *An Ore-type theorem for $[3]$-graphs*,
[arXiv:2505.12035](https://arxiv.org/abs/2505.12035) (2025), Conjecture 7.

A *$[3]$-graph* $\mathcal{H}$ on $n$ vertices is a simple hypergraph in which every edge has size
in $[3] = \{1, 2, 3\}$. Its *shadow* $\partial \mathcal{H}$ is the simple graph on the same vertex
set in which two distinct vertices are adjacent if and only if they belong to a common hyperedge of
$\mathcal{H}$. A *Hamiltonian Berge cycle* in $\mathcal{H}$ is a cyclic ordering
$v_0, v_1, \dots, v_{n-1}$ of all $n$ vertices together with $n$ distinct hyperedges
$e_0, e_1, \dots, e_{n-1} \in \mathcal{H}$ such that $\{v_i, v_{i+1 \bmod n}\} \subseteq e_i$
for every $i$.

Li, Lu, and Luo prove that for $n \ge 6$, if every pair of non-adjacent vertices $u, v$ in a
$[3]$-graph $\mathcal{H}$ on $n$ vertices satisfies
$d_{\partial \mathcal{H}}(u) + d_{\partial \mathcal{H}}(v) \ge n + 65$, then $\mathcal{H}$
contains a Hamiltonian Berge cycle, and conjecture that $n + 1$ suffices.
-/

@[expose] public section

namespace OreThreeGraphs

/-- The shadow graph $\partial \mathcal{H}$ of a hypergraph `E` on `Fin n`: two distinct
vertices are adjacent if they lie in a common hyperedge. -/
def shadow {n : ℕ} (E : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ e ∈ E, u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ ⟨hne, e, he, hu, hv⟩ => ⟨hne.symm, e, he, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The degree of a vertex `u` in the shadow graph $\partial \mathcal{H}$, i.e. the number of
neighbors of `u` in $\mathcal{H}$. -/
noncomputable def shadowDeg {n : ℕ} (E : Finset (Finset (Fin n))) (u : Fin n) : ℕ :=
  letI := Classical.decPred (fun v => (shadow E).Adj u v)
  (Finset.univ.filter fun v => (shadow E).Adj u v).card

/-- A hypergraph `E` on `Fin n` (with `n ≥ 1`) contains a *Hamiltonian Berge cycle* if there
is a permutation `v` of `Fin n` and `n` distinct hyperedges `e 0, ..., e (n - 1) ∈ E` such
that `{v i, v ((i + 1) % n)} ⊆ e i` for every `i : Fin n`. -/
def HasHamiltonianBergeCycle {n : ℕ} (hn : 1 ≤ n) (E : Finset (Finset (Fin n))) : Prop :=
  ∃ (v : Equiv.Perm (Fin n)) (e : Fin n → Finset (Fin n)),
    Function.Injective e ∧
    (∀ i : Fin n, e i ∈ E) ∧
    (∀ i : Fin n, v i ∈ e i ∧ v ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∈ e i)

/--
**Li–Lu–Luo Conjecture (2025), Conjecture 7:**
Let $n \ge 6$, and let $\mathcal{H}$ be a $[3]$-graph on $n$ vertices (every hyperedge has size
between $1$ and $3$) such that every pair of distinct non-adjacent vertices $u, v$ satisfies
$d_{\partial \mathcal{H}}(u) + d_{\partial \mathcal{H}}(v) \ge n + 1$.
Then $\mathcal{H}$ contains a Hamiltonian Berge cycle.
-/
@[category research open, AMS 5]
theorem ore_three_graph_hamiltonian_berge_cycle (n : ℕ) (hn : 6 ≤ n)
    (E : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ E, 1 ≤ e.card ∧ e.card ≤ 3)
    (hore : ∀ u v : Fin n, u ≠ v → ¬ (shadow E).Adj u v →
      shadowDeg E u + shadowDeg E v ≥ n + 1) :
    HasHamiltonianBergeCycle (by omega) E := by
  sorry

end OreThreeGraphs
