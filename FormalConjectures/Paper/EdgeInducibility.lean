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
# Edge-Inducibility Conjectures for Cycles and Paths

*References:*
- Yichen Wang, Xiamiao Zhao, and Mei Lu, *Edge version of the inducibility via the entropy method*,
  arXiv:2509.17502 (2025), Conjectures 1.8, 1.9, and 1.10.
- N. Pippenger and M. C. Golumbic, *The inducibility of graphs*, J. Combin. Theory Ser. B **19**
  (1975), 189–203.
-/

@[expose] public section

namespace EdgeInducibility

open Filter SimpleGraph

/-- The cycle graph $C_k$ on $k$ vertices (`Fin k`), where $i$ and $j$ are adjacent iff
$(i - j = 1)$ or $(j - i = 1)$ modulo $k$ (with $i \neq j$). -/
def cycleGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The path graph $P_k$ on $k$ vertices (`Fin k`), where $i$ and $j$ are adjacent iff
$|i - j| = 1$. -/
def pathGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- The number $c(G, H)$ of induced copies of a finite graph $H$ in a finite graph $G$, i.e.,
the number of vertex subsets $S \subseteq V(G)$ whose induced subgraph $G[S]$ is isomorphic
to $H$. -/
noncomputable def inducedCopyCount {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Finset V => Nonempty (G.induce (S : Set V) ≃g H))).card

/-- The edge-inducibility $\rho(H, m) = \max \{ c(G, H) \mid |E(G)| = m \}$: the maximum number
of induced copies of $H$ in a finite simple graph $G$ with exactly $m$ edges. -/
noncomputable def edgeInducibility {W : Type*} [Fintype W]
    (H : SimpleGraph W) (m : ℕ) : ℕ := by
  classical
  exact sSup { c : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.edgeFinset.card = m ∧ inducedCopyCount G H = c }

/--
**Wang–Zhao–Lu Conjecture 1.8** (arXiv:2509.17502):
For every integer $k \ge 5$, the maximum number of induced copies of the $k$-cycle $C_k$ in a
graph with $m$ edges satisfies
$$\rho(C_k, m) = (1 + o(1)) \left(\frac{m}{k}\right)^{k / 2}$$
as $m \to \infty$.
-/
@[category research open, AMS 5]
theorem edge_inducibility_cycle (k : ℕ) (hk : 5 ≤ k) :
    Tendsto
      (fun m : ℕ =>
        (edgeInducibility (cycleGraph k) m : ℝ) / ((m : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2))
      atTop (nhds 1) := by
  sorry

/--
**Wang–Zhao–Lu Conjecture 1.9** (arXiv:2509.17502):
For every even integer $k \ge 4$, the maximum number of induced copies of the $k$-vertex path
$P_k$ in a graph with $m$ edges satisfies
$$\rho(P_k, m) = (1 + o(1)) (k + 1) \left(\frac{m}{k + 1}\right)^{k / 2}$$
as $m \to \infty$.
-/
@[category research open, AMS 5]
theorem edge_inducibility_path_even (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    Tendsto
      (fun m : ℕ =>
        (edgeInducibility (pathGraph k) m : ℝ) /
          (((k : ℝ) + 1) * ((m : ℝ) / ((k : ℝ) + 1)) ^ ((k : ℝ) / 2)))
      atTop (nhds 1) := by
  sorry

/--
**Wang–Zhao–Lu Conjecture 1.10** (arXiv:2509.17502):
For every odd integer $k \ge 5$, the maximum number of induced copies of the $k$-vertex path
$P_k$ in a graph with $m$ edges satisfies
$$\rho(P_k, m) = (1 + o(1)) \cdot 4 \left(\frac{m}{k + 1}\right)^{(k + 1) / 2}$$
as $m \to \infty$.
-/
@[category research open, AMS 5]
theorem edge_inducibility_path_odd (k : ℕ) (hk : 5 ≤ k) (hodd : Odd k) :
    Tendsto
      (fun m : ℕ =>
        (edgeInducibility (pathGraph k) m : ℝ) /
          (4 * ((m : ℝ) / ((k : ℝ) + 1)) ^ (((k : ℝ) + 1) / 2)))
      atTop (nhds 1) := by
  sorry

end EdgeInducibility
