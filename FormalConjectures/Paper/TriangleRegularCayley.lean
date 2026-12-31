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
# Sheffield–Xi Conjecture on $(r, c)$-Triangle-Regular Abelian Cayley Graphs

*References:*
- Nathan S. Sheffield and Zoe Xi, *Graphs With the Same Edge Count in Each Neighborhood*,
  arXiv:2507.14473 (2025), Conjecture 1.
- Y. Caro, J. Lauri, C. Mifsud, R. Yuster, and C. Zarb, *Graphs with the same number of edges in
  each neighborhood*, arXiv:2405.13424 (2024).
-/

@[expose] public section

namespace TriangleRegularCayley

open SimpleGraph

/-- A finite simple graph $G$ is **$(r, c)$-triangle-regular** if it is $r$-regular and for every
vertex $v$, the subgraph induced by the open neighborhood $N_G(v)$ has exactly $c$ edges. -/
def IsTriangleRegular {V : Type*} [Fintype V] (G : SimpleGraph V) (r c : ℕ) : Prop := by
  classical
  exact G.IsRegularOfDegree r ∧
    ∀ v : V, (G.induce (G.neighborSet v)).edgeFinset.card = c

/-- The undirected Cayley graph of an additive abelian group $A$ with respect to a symmetric
connection set $S \subseteq A \setminus \{0\}$, where $x$ and $y$ are adjacent iff
$x - y \in S$. -/
def abelianCayleyGraph (A : Type*) [AddCommGroup A] (S : Finset A)
    (h0 : (0 : A) ∉ S) (hsym : ∀ s ∈ S, -s ∈ S) : SimpleGraph A where
  Adj x y := x - y ∈ S
  symm := ⟨fun x y h => by
    have := hsym (x - y) h
    simpa [neg_sub] using this⟩
  loopless := ⟨fun x h => h0 (by simpa using h)⟩

/--
**Sheffield–Xi Conjecture 1** (arXiv:2507.14473):
For any $r, c \in \mathbb{N}$, if there exists a finite nonempty $(r, c)$-triangle-regular graph,
then there exists a finite $(r, c)$-triangle-regular abelian Cayley graph.
-/
@[category research open, AMS 5]
theorem triangle_regular_abelian_cayley (r c : ℕ)
    (h : ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      IsTriangleRegular G r c) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (S : Finset A)
      (h0 : (0 : A) ∉ S) (hsym : ∀ s ∈ S, -s ∈ S),
      IsTriangleRegular (abelianCayleyGraph A S h0 hsym) r c := by
  sorry

end TriangleRegularCayley
