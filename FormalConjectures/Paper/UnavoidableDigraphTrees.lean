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
# Unavoidable oriented trees and subdivided in-stars in digraphs of large minimum out-degree

*Reference:* Tomáš Hons, Tereza Klimošová, Gaurav Kucheriya, David Mikšaník, Josef Tkadlec,
and Mykhaylo Tyomkyn, *Unavoidable subgraphs in digraphs with large out-degrees*,
[arXiv:2504.20616](https://arxiv.org/abs/2504.20616) (2025/2026), Conjectures 1.4 and 1.7.

A finite oriented tree $T$ is *$\delta^+$-enforcible* if there exists $d = d(T)$ such that every
nonempty finite loopless digraph $G$ with minimum out-degree $\delta^+(G) \ge d$ contains $T$ as
a subgraph. Letting $h_T : V(T) \to \mathbb{Z}$ be a height function satisfying
$h_T(v) = h_T(u) + 1$ for every directed edge $(u, v)$ of $T$, the tree $T$ is *grounded* if
$h_T$ is constant on the set of vertices of in-degree at least $2$.

Hons et al. prove that every $\delta^+$-enforcible tree is grounded (Theorem 1.3), and
conjecture the converse (Conjecture 1.4, the *KAMAK tree conjecture*). They also formulate
the *Giant spider conjecture* (Conjecture 1.7), giving tight linear minimum out-degree bounds
for finding the $(k-1)$-subdivision $S^-_{k,\ell}$ of the in-star with $\ell$ leaves in digraphs
and oriented graphs.
-/

@[expose] public section

namespace UnavoidableDigraphTrees

/-- A finite loopless directed graph on a vertex type `V`. Opposite edges between a pair of
distinct vertices are permitted. -/
structure Digraph (V : Type*) where
  /-- The directed edge relation. -/
  adj : V → V → Prop
  /-- There are no self-loops. -/
  loopless : ∀ v, ¬ adj v v

/-- A digraph is an *oriented graph* if between any two vertices there is at most one directed
edge. -/
def Digraph.IsOriented {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v, D.adj u v → ¬ D.adj v u

/-- The underlying undirected simple graph of a digraph. -/
def Digraph.toSimpleGraph {V : Type*} (D : Digraph V) : SimpleGraph V where
  Adj u v := D.adj u v ∨ D.adj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (D.loopless v) (D.loopless v)⟩

/-- An *oriented tree* is an oriented graph whose underlying simple graph is a tree. -/
def Digraph.IsOrientedTree {V : Type*} (T : Digraph V) : Prop :=
  T.IsOriented ∧ T.toSimpleGraph.IsTree

/-- The out-degree of a vertex `v` in a finite digraph `D`. -/
noncomputable def Digraph.outDeg {V : Type*} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  letI := Classical.decPred (fun w => D.adj v w)
  (Finset.univ.filter fun w => D.adj v w).card

/-- The in-degree of a vertex `v` in a finite digraph `D`. -/
noncomputable def Digraph.inDeg {V : Type*} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  letI := Classical.decPred (fun u => D.adj u v)
  (Finset.univ.filter fun u => D.adj u v).card

/-- `H` is contained as a subgraph in `G` if there is an injective map on vertices preserving
directed edges. -/
def Digraph.IsSubgraph {U V : Type*} (H : Digraph U) (G : Digraph V) : Prop :=
  ∃ f : U → V, Function.Injective f ∧ ∀ u₁ u₂, H.adj u₁ u₂ → G.adj (f u₁) (f u₂)

/-- An oriented tree `T` is *grounded* if it admits a height function $h : V(T) \to \mathbb{Z}$
(with $h(v) = h(u) + 1$ for every directed edge $(u, v)$) that is constant on all vertices of
in-degree at least $2$. -/
def Digraph.IsGrounded {V : Type*} [Fintype V] (T : Digraph V) : Prop :=
  ∃ h : V → ℤ,
    (∀ u v, T.adj u v → h v = h u + 1) ∧
    ∃ c : ℤ, ∀ v : V, 2 ≤ T.inDeg v → h v = c

/-- The $(k-1)$-subdivision $S^-_{k,\ell}$ of the in-star with $\ell$ leaves: a center vertex
`none` together with $\ell$ vertex-disjoint directed paths of length $k$ oriented toward
`none`. -/
def subdividedInStar (k ℓ : ℕ) : Digraph (Option (Fin ℓ × Fin k)) where
  adj u v :=
    match u, v with
    | some (i, j), some (i', j') => i = i' ∧ j.val + 1 = j'.val
    | some (_, j), none => j.val + 1 = k
    | none, _ => False
  loopless u := by
    cases u with
    | none => simp
    | some p =>
      rcases p with ⟨i, j⟩
      intro h
      omega

/--
**Hons–Klimošová–Kucheriya–Mikšaník–Tkadlec–Tyomkyn Conjecture (2025), Conjecture 1.4
(KAMAK tree conjecture):**
Every grounded finite oriented tree $T$ is $\delta^+$-enforcible: there exists $d \in \mathbb{N}$
such that every nonempty finite digraph $G$ with minimum out-degree at least $d$ contains $T$ as
a subgraph.
-/
@[category research open, AMS 5]
theorem kamak_tree_conjecture (n : ℕ) (T : Digraph (Fin n))
    (hT : T.IsOrientedTree) (hg : T.IsGrounded) :
    ∃ d : ℕ, ∀ (m : ℕ), 1 ≤ m → ∀ (G : Digraph (Fin m)),
      (∀ v : Fin m, d ≤ G.outDeg v) → T.IsSubgraph G := by
  sorry

/--
**Hons–Klimošová–Kucheriya–Mikšaník–Tkadlec–Tyomkyn Conjecture (2025), Conjecture 1.7(i)
(Giant spider conjecture for digraphs):**
For all integers $k \ge 2$ and $\ell \ge 1$, every nonempty finite digraph $G$ with minimum
out-degree $\delta^+(G) \ge k \ell$ contains the $(k-1)$-subdivision $S^-_{k,\ell}$ of the
in-star with $\ell$ leaves as a subgraph.
-/
@[category research open, AMS 5]
theorem giant_spider_digraph (k ℓ : ℕ) (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    (m : ℕ) (hm : 1 ≤ m) (G : Digraph (Fin m))
    (hdeg : ∀ v : Fin m, k * ℓ ≤ G.outDeg v) :
    (subdividedInStar k ℓ).IsSubgraph G := by
  sorry

/--
**Hons–Klimošová–Kucheriya–Mikšaník–Tkadlec–Tyomkyn Conjecture (2025), Conjecture 1.7(ii)
(Giant spider conjecture for oriented graphs):**
For all integers $k \ge 2$ and $\ell \ge 1$, every nonempty finite oriented graph $G$ with
minimum out-degree $\delta^+(G) \ge k \ell / 2$ contains the $(k-1)$-subdivision $S^-_{k,\ell}$
of the in-star with $\ell$ leaves as a subgraph.
-/
@[category research open, AMS 5]
theorem giant_spider_oriented_graph (k ℓ : ℕ) (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    (m : ℕ) (hm : 1 ≤ m) (G : Digraph (Fin m)) (hor : G.IsOriented)
    (hdeg : ∀ v : Fin m, k * ℓ ≤ 2 * G.outDeg v) :
    (subdividedInStar k ℓ).IsSubgraph G := by
  sorry

end UnavoidableDigraphTrees
