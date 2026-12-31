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
# Laplacian degrees of a graph

Let $t_k$ be the $k$-th largest Laplacian eigenvalue of a connected graph $G$ on $n$ vertices,
and let $c_k = t_k + k - 2$ be its $k$-th Laplacian degree. Let $d_k$ be the $k$-th largest
vertex degree. Guo conjectured that $c_k \ge d_k$ for $1 \le k \le n-1$.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/laplacian_degrees_of_a_graph)
* J.-M. Guo, On the third largest Laplacian eigenvalue of a graph, Linear Multilinear Algebra 55 (2007), 93–102.
-/

@[expose] public section

open SimpleGraph

namespace LaplacianDegrees

/-- The `k`-th largest Laplacian eigenvalue, with `k` starting at `1`. -/
noncomputable def laplacianEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  if h : 0 < k ∧ k ≤ Fintype.card V then
    (SimpleGraph.isHermitian_lapMatrix ℝ G).eigenvalues₀ ⟨k - 1, by
      have := h.2
      simpa using Nat.sub_lt_left_of_lt_add (Nat.succ_le_of_lt h.1) (by omega)⟩
  else 0

/-- The `k`-th largest vertex degree, with `k` starting at `1`. -/
noncomputable def degreeDescending {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  if _h : 0 < k ∧ k ≤ Fintype.card V then
    ((Finset.univ.val.map fun v : V => G.degree v).sort (· ≥ ·)).getD (k - 1) 0
  else 0

/-- The `k`-th Laplacian degree $c_k = t_k + k - 2$. -/
noncomputable def laplacianDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  laplacianEigenvalue G k + k - 2

/--
**Laplacian degrees of a graph.**

If $G$ is a connected graph on $n$ vertices, then $c_k(G) \ge d_k(G)$ for every
$k = 1, \ldots, n-1$.
-/
@[category research open, AMS 5]
theorem laplacian_degrees :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected →
        ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
          (degreeDescending G k : ℝ) ≤ laplacianDegree G k := by
  sorry

/-- The Laplacian of a graph is Hermitian. -/
@[category test, AMS 5]
theorem laplacian_is_hermitian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (lapMatrix ℝ G).IsHermitian :=
  SimpleGraph.isHermitian_lapMatrix ℝ G

/-- A complete graph on one vertex is connected. -/
@[category test, AMS 5]
theorem connected_fin_one : (⊤ : SimpleGraph (Fin 1)).Connected :=
  connected_top

/-- Every vertex of the one-vertex graph has degree zero. -/
@[category test, AMS 5]
theorem degree_fin_one (v : Fin 1) : (⊤ : SimpleGraph (Fin 1)).degree v = 0 := by
  simp [degree]

end LaplacianDegrees
