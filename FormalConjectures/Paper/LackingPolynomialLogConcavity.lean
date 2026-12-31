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
# Log-concavity of the lacking polynomial of complete bipartite graphs

*Reference:* Amal Alofi and Mark Dukes, *A note on the lacking polynomial of the complete
bipartite graph*, [arXiv:2411.02667](https://arxiv.org/abs/2411.02667) (2024), Conjecture 13.

For a finite connected simple graph $G$ with a distinguished sink vertex $s$, the *lacking
polynomial* $L_G(x) = \sum_{c \in \mathsf{Sto}(G)} x^{\ell(c)}$ (introduced by Chan, Marckert,
and Selig, 2013) is the generating function of the lacking number
$\ell(c) = \sum_{v \neq s} (\deg(v) - c(v) - 1)$ over all stochastically recurrent
configurations $c$ of the stochastic sandpile model on $G$.

Alofi and Dukes consider the complete bipartite graph $K_{m,n}$ with sink $v_0$ in the
part of size $m$, prove that the coefficient sequences of $L_{2,n}(x)$ and $L_{m,2}(x)$ are
log-concave, and conjecture that the coefficients of $L_{m,n}(x)$ are log-concave (and in
particular unimodal) for all $m, n \ge 2$.
-/

@[expose] public section

namespace LackingPolynomialLogConcavity

/-- A stable sandpile configuration on the complete bipartite graph $K_{m,n}$ whose sink is the
vertex $0$ in the part of size $m$. Each non-sink vertex in the $m$-part has degree $n$ and
carries fewer than $n$ grains, while each vertex in the $n$-part has degree $m$ and carries
fewer than $m$ grains. -/
abbrev StableConfig (m n : ℕ) :=
  ({i : Fin m // i.val ≠ 0} → Fin n) × (Fin n → Fin m)

/-- A stable configuration on $K_{m,n}$ is *stochastically recurrent* if there exists an
orientation $\mathcal{O}$ of the edges of $K_{m,n}$ (encoded as a function
$O : \mathrm{Fin}\, m \to \mathrm{Fin}\, n \to \mathrm{Bool}$, where `true` directs
the edge from the $m$-part to the $n$-part and `false` directs it from the $n$-part to the
$m$-part) such that every non-sink vertex has out-degree at most its number of grains. -/
def IsStochasticallyRecurrent (m n : ℕ) (c : StableConfig m n) : Prop :=
  ∃ O : Fin m → Fin n → Bool,
    (∀ i : {i : Fin m // i.val ≠ 0},
      (Finset.univ.filter fun j : Fin n => O i.val j = true).card ≤ (c.1 i).val) ∧
    (∀ j : Fin n,
      (Finset.univ.filter fun i : Fin m => O i j = false).card ≤ (c.2 j).val)

/-- The *lacking number* $\ell(c) = \sum_{v \neq s} (\deg(v) - c(v) - 1)$ of a stable
configuration $c$ on $K_{m,n}$. -/
def lackingNumber (m n : ℕ) (c : StableConfig m n) : ℕ :=
  (∑ i : {i : Fin m // i.val ≠ 0}, (n - (c.1 i).val - 1)) +
  (∑ j : Fin n, (m - (c.2 j).val - 1))

/-- The $k$-th coefficient $[x^k] L_{m,n}(x)$ of the lacking polynomial of $K_{m,n}$, counting
the stochastically recurrent configurations on $K_{m,n}$ with lacking number $k$. -/
noncomputable def lackingCoeff (m n k : ℕ) : ℕ :=
  letI := Classical.decPred (fun c : StableConfig m n =>
    IsStochasticallyRecurrent m n c ∧ lackingNumber m n c = k)
  (Finset.univ.filter fun c : StableConfig m n =>
    IsStochasticallyRecurrent m n c ∧ lackingNumber m n c = k).card

/--
**Alofi–Dukes Conjecture (2024), Part (i):**
For all integers $m, n \ge 2$, the sequence of coefficients of the lacking polynomial
$L_{m,n}(x)$ of the complete bipartite graph $K_{m,n}$ is log-concave:
$$([x^k] L_{m,n}(x))^2 \ge ([x^{k-1}] L_{m,n}(x)) \cdot ([x^{k+1}] L_{m,n}(x))$$
for every $k \ge 1$.
-/
@[category research open, AMS 5]
theorem lacking_polynomial_log_concave (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∀ k : ℕ, 1 ≤ k →
      (lackingCoeff m n k) ^ 2 ≥ lackingCoeff m n (k - 1) * lackingCoeff m n (k + 1) := by
  sorry

/--
**Alofi–Dukes Conjecture (2024), Part (ii):**
For all integers $m, n \ge 2$, the sequence of coefficients of the lacking polynomial
$L_{m,n}(x)$ of the complete bipartite graph $K_{m,n}$ is unimodal: there exists an index $k_0$
such that the coefficients are non-decreasing up to $k_0$ and non-increasing from $k_0$ onward.
-/
@[category research open, AMS 5]
theorem lacking_polynomial_unimodal (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ k₀ : ℕ,
      (∀ i j : ℕ, i ≤ j → j ≤ k₀ → lackingCoeff m n i ≤ lackingCoeff m n j) ∧
      (∀ i j : ℕ, k₀ ≤ i → i ≤ j → lackingCoeff m n j ≤ lackingCoeff m n i) := by
  sorry

end LackingPolynomialLogConcavity
