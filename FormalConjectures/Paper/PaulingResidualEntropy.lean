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
# Pauling's Residual Entropy Conjecture for Regular Graphs

*References:*
- Mahdieh Hasheminezhad, Mikhail Isaev, Brendan D. McKay, and Rui-Ray Zhang,
  *On Pauling's residual entropy estimate for regular graphs with growing degree*,
  arXiv:2509.20671 (2025), Conjecture 1.1.
- M. Isaev, B. D. McKay, and R.-R. Zhang, *Correlation functions of the random-cluster model
  and Eulerian orientations*, Conjecture 2.2 (cited as [6] in arXiv:2509.20671).
- L. Pauling, *The structure and entropy of ice and of other crystals with some randomness of
  atomic arrangement*, J. Amer. Chem. Soc. **57** (1935), 2680–2684.
-/

@[expose] public section

namespace PaulingResidualEntropy

open Filter SimpleGraph

/-- A Boolean relation `O : V → V → Bool` is an **Eulerian orientation** of a finite simple
graph `G` if it assigns a unique direction to every edge of `G`, assigns no arcs to
non-edges, and has equal in-degree and out-degree at every vertex. -/
def IsEulerianOrientation {V : Type*} [Fintype V] (G : SimpleGraph V)
    (O : V → V → Bool) : Prop :=
  (∀ u v : V, G.Adj u v → O u v = !O v u) ∧
  (∀ u v : V, ¬ G.Adj u v → O u v = false) ∧
  (∀ v : V, (Finset.univ.filter fun u => O u v).card =
            (Finset.univ.filter fun u => O v u).card)

/-- The number $\mathrm{EO}(G)$ of Eulerian orientations of a finite simple graph $G$. -/
noncomputable def eulerianOrientationCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (IsEulerianOrientation G)).card

/-- The normalized log-number of Eulerian orientations
$\rho(G) = \frac{1}{|V(G)|} \log \mathrm{EO}(G)$. -/
noncomputable def eulerianEntropy {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  Real.log (eulerianOrientationCount G : ℝ) / (n : ℝ)

/-- Pauling's residual entropy estimate for a $d$-regular graph with even degree $d$:
$$\widehat{\rho}(d) = \log \binom{d}{d/2} - \frac{d}{2} \log 2.$$ -/
noncomputable def paulingEstimate (d : ℕ) : ℝ :=
  Real.log ((d.choose (d / 2)) : ℝ) - ((d : ℝ) / 2) * Real.log 2

/--
**Pauling's Residual Entropy Conjecture for Regular Graphs** (Isaev–McKay–Zhang; Conjecture 1.1
of Hasheminezhad–Isaev–McKay–Zhang, arXiv:2509.20671):
If $(G_k)_{k \ge 0}$ is a sequence of $d_k$-regular graphs on $n_k > 0$ vertices with
$n_k \to \infty$ and even degrees $d_k \to \infty$, then
$$\rho(G_k) = \widehat{\rho}(d_k) + o(1) \quad \text{as } k \to \infty.$$
-/
@[category research open, AMS 5 82]
theorem pauling_residual_entropy_regular
    (n d : ℕ → ℕ) (G : (k : ℕ) → SimpleGraph (Fin (n k)))
    [∀ k, DecidableRel (G k).Adj]
    (hn_pos : ∀ k, 0 < n k)
    (hd_even : ∀ k, Even (d k))
    (hreg : ∀ k, (G k).IsRegularOfDegree (d k))
    (hn_top : Tendsto n atTop atTop)
    (hd_top : Tendsto d atTop atTop) :
    Tendsto (fun k => eulerianEntropy (G k) - paulingEstimate (d k)) atTop (nhds 0) := by
  sorry

end PaulingResidualEntropy
