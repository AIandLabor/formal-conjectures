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
# Circular flow numbers of `r`-graphs

A `(2t+1)`-regular graph is a `(2t+1)`-graph if every odd set of vertices has
edge-cut of size at least `2t+1`.

For every integer `t > 1`, if `G` is a `(2t+1)`-graph, then the circular flow
number of `G` is at most `2 + 2/t`.

*Reference:* [Open Problem Garden, Circular flow numbers of r-graphs](https://openproblemgarden.org/op/circular_flow_numbers_of_r_graphs)
-/

@[expose] public section

namespace CircularFlowRGraphs

/-- An orientation of the edges of `G`, recorded by choosing a tail for each edge. -/
def Oriented {V : Type*} (G : SimpleGraph V) := G.edgeSet → V

/-- The chosen tail is an endpoint of the edge. -/
def IsOrientation {V : Type*} (G : SimpleGraph V) (tail : Oriented G) : Prop :=
  ∀ e : G.edgeSet, tail e ∈ (e : Sym2 V)

/-- A nowhere-zero `r`-flow: an orientation and a real edge function with
`1 ≤ φ(e) ≤ r - 1` along the chosen orientation, satisfying conservation at every vertex. -/
noncomputable def HasNowhereZeroFlow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) : Prop :=
  ∃ (tail : Oriented G) (φ : G.edgeSet → ℝ),
    IsOrientation G tail ∧
    (∀ e, 1 ≤ φ e ∧ φ e ≤ r - 1) ∧
    ∀ v : V,
      (∑ e : G.edgeSet, if tail e = v then φ e else 0) =
      (∑ e : G.edgeSet, if h : tail e ∈ (e : Sym2 V) then
          if Sym2.Mem.other h = v then φ e else 0 else 0)

/-- The number of edges of `G` with exactly one endpoint in `X`. -/
def cutSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e =>
    ∃ u v, e = s(u, v) ∧ ((u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X))).card

/-- `G` is a `(2t+1)`-graph: it is `(2t+1)`-regular and every odd vertex set
has cut size at least `2t+1`. -/
def IsOddRGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Prop :=
  G.IsRegularOfDegree (2 * t + 1) ∧
    ∀ X : Finset V, Odd X.card → 2 * t + 1 ≤ cutSize G X

/--
**Circular flow numbers of `r`-graphs.**

For every integer `t > 1`, every `(2t+1)`-graph has circular flow number at most
`2 + 2/t`.
-/
@[category research open, AMS 5]
theorem circular_flow_r_graphs :
    ∀ t : ℕ, 1 < t →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsOddRGraph G t →
          HasNowhereZeroFlow G (2 + 2 / (t : ℝ)) := by
  sorry

/-- The empty cut has size zero. -/
@[category test, AMS 5]
theorem cut_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : cutSize G ∅ = 0 := by
  simp [cutSize]

/-- A regular graph of degree `2t+1` has odd degree. -/
@[category test, AMS 5]
theorem odd_degree (t : ℕ) : Odd (2 * t + 1) := by
  exact odd_two_mul_add_one t

/-- The bound `2 + 2/t` is greater than 2 when `t > 1`. -/
@[category test, AMS 5]
theorem bound_gt_two (t : ℕ) (ht : 1 < t) : (2 : ℝ) < 2 + 2 / (t : ℝ) := by
  have : (0 : ℝ) < t := by exact_mod_cast (lt_trans Nat.zero_lt_one ht)
  have : (0 : ℝ) < 2 / (t : ℝ) := by positivity
  linarith

end CircularFlowRGraphs
