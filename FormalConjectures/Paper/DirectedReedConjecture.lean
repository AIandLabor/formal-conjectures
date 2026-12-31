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
# Directed Reed's Conjecture (Kawarabayashi–Picasarri-Arrieta)

*References:*
- Ararat Harutyunyan, Ken-ichi Kawarabayashi, Lucas Picasarri-Arrieta, and Gil Puig i Surroca,
  *$(\Delta - 1)$-dicolouring of digraphs*, arXiv:2507.10266 (2025), Conjecture 5.
- K. Kawarabayashi and L. Picasarri-Arrieta, *Directed Reed's conjecture* (cited as [26] in
  arXiv:2507.10266).
-/

@[expose] public section

namespace DirectedReedConjecture

/-- The in-degree $d^-(v) = |\{u : u \to v\}|$ of a vertex $v$ in a finite digraph $D$. -/
noncomputable def inDegree {V : Type*} [Fintype V] (D : V → V → Prop) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u => D u v).card

/-- The out-degree $d^+(v) = |\{u : v \to u\}|$ of a vertex $v$ in a finite digraph $D$. -/
noncomputable def outDegree {V : Type*} [Fintype V] (D : V → V → Prop) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u => D v u).card

/-- The geometric maximum degree
$\tilde{\Delta}(D) = \max_{v \in V(D)} \sqrt{d^-(v) \cdot d^+(v)}$ of a finite digraph $D$
(taken to be $0$ if $V$ is empty). -/
noncomputable def geomMaxDegree {V : Type*} [Fintype V] (D : V → V → Prop) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.sup' h fun v => Real.sqrt ((inDegree D v : ℝ) * (outDegree D v : ℝ))
  else 0

/-- A subset $S \subseteq V$ is a **biclique** of $D$ if every pair of distinct vertices in $S$
has arcs in both directions. -/
def IsBiclique {V : Type*} (D : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → D u v ∧ D v u

/-- The **biclique number** $\overleftrightarrow{\omega}(D)$: the maximum cardinality of a
biclique in a finite digraph $D$. -/
noncomputable def bicliqueNumber {V : Type*} [Fintype V] (D : V → V → Prop) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset V)).filter (IsBiclique D)).sup Finset.card

/-- A **$k$-dicolouring** of a digraph $D$ is a colouring $\varphi : V \to \mathrm{Fin}\, k$
such that every colour class induces an acyclic subdigraph (no directed cycle). -/
def HasDicoloring {V : Type*} (D : V → V → Prop) (k : ℕ) : Prop :=
  ∃ φ : V → Fin k, ∀ (c : Fin k) (u : V),
    ¬ Relation.TransGen (fun x y => φ x = c ∧ φ y = c ∧ D x y) u u

/-- The **dichromatic number** $\vec{\chi}(D)$: the smallest $k \in \mathbb{N}$ such that $D$
admits a $k$-dicolouring. -/
noncomputable def dichromaticNumber {V : Type*} (D : V → V → Prop) : ℕ :=
  sInf { k : ℕ | HasDicoloring D k }

/--
**Directed Reed's Conjecture** (Kawarabayashi–Picasarri-Arrieta; Conjecture 5 of
arXiv:2507.10266):
Every finite loopless digraph $D$ satisfies
$$\vec{\chi}(D) \le \left\lceil \frac{1}{2} \left( \tilde{\Delta}(D) + 1 + \overleftrightarrow{\omega}(D) \right) \right\rceil.$$
-/
@[category research open, AMS 5]
theorem directed_reed_conjecture {V : Type*} [Fintype V] (D : V → V → Prop)
    (hloopless : ∀ v : V, ¬ D v v) :
    dichromaticNumber D ≤
      Nat.ceil ((geomMaxDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) := by
  sorry

end DirectedReedConjecture
