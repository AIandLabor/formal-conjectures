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
# Half-integral flow polynomial values

Mohar asked whether the flow polynomial of every 2-edge-connected graph is positive
at $5.5$. Seymour's theorem gives positivity at every integer $k \ge 6$.

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/half_integral_flow_polynomial_values)
-/

@[expose] public section

open SimpleGraph

namespace HalfIntegralFlowPolynomial

/-- An oriented edge of `G`, recorded by an ordered pair of adjacent vertices. -/
def OrientedEdge {V : Type*} (G : SimpleGraph V) := {p : V × V // G.Adj p.1 p.2}

noncomputable instance {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (OrientedEdge G) := by
  classical
  exact Subtype.fintype _

/-- A nowhere-zero `k`-flow on an orientation of `G`: a nonzero value on each oriented edge,
opposite values on opposite orientations, and conservation at every vertex. -/
noncomputable def IsNowhereZeroFlow {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ)
    (f : OrientedEdge G → ZMod k) : Prop :=
  (∀ e, f e ≠ 0) ∧
  (∀ e : OrientedEdge G, ∀ h : G.Adj e.1.2 e.1.1,
      f ⟨(e.1.2, e.1.1), h⟩ = - f e) ∧
  (∀ v : V, ∑ e : OrientedEdge G, (if e.1.1 = v then f e else 0) = 0)

/-- The number of nowhere-zero `k`-flows, divided by the number of orientations.
Each orientation is counted once for every choice of direction on each edge, so we
count flows on all orientations and divide by `2 ^ |E|`. -/
noncomputable def nowhereZeroFlowCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  Nat.card {f : OrientedEdge G → ZMod k // IsNowhereZeroFlow G k f} / 2 ^ G.edgeFinset.card

/-- `P` is the flow polynomial of `G` if it agrees with the nowhere-zero `k`-flow count
at every integer `k ≥ 1`. -/
def IsFlowPolynomial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Polynomial ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → P.eval (k : ℝ) = nowhereZeroFlowCount G k

/-- A graph is 2-edge-connected if it is connected and has no bridge. -/
def IsTwoEdgeConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e

/--
**Half-integral flow polynomial values.**

Is $\Phi(G, 5.5) > 0$ for every finite 2-edge-connected graph $G$?
-/
@[category research open, question, AMS 5]
theorem half_integral_flow_polynomial_values :
    ∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), IsTwoEdgeConnected G →
        ∀ P : Polynomial ℝ, IsFlowPolynomial G P → 0 < P.eval (11 / 2) := by
  sorry

/-- A connected graph with a bridge is not 2-edge-connected. -/
@[category test, AMS 5]
theorem not_two_edge_connected_of_bridge {V : Type*} (G : SimpleGraph V)
    (e : Sym2 V) (he : e ∈ G.edgeSet) (hb : G.IsBridge e) :
    ¬ IsTwoEdgeConnected G := by
  intro h
  exact h.2 e he hb

/-- The zero polynomial evaluates to zero at `11/2`. -/
@[category test, AMS 5]
theorem eval_zero_poly : (0 : Polynomial ℝ).eval (11 / 2) = 0 := by
  simp

/-- `K_1` is connected. -/
@[category test, AMS 5]
theorem connected_fin_one : (⊤ : SimpleGraph (Fin 1)).Connected := by
  exact SimpleGraph.connected_top

end HalfIntegralFlowPolynomial
