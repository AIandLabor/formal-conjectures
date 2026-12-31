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
# Alon–Tarsi Conjecture for Hypergraph Polynomials

*References:*
- Marcin Anholcer, Bartłomiej Bosek, Grzegorz Gutowski, Michał Lasoń, Jakub Przybyło,
  Oriol Serra, Lluís Vena, and Mariusz Zając, *Alon–Tarsi for hypergraphs*,
  arXiv:2501.00157 (2025/2026), Conjecture 4.
-/

@[expose] public section

namespace HypergraphAlonTarsi

open MvPolynomial

/-- A **hypergraph polynomial** of a finite (multi)hypergraph $H = (\mathrm{Fin}\, n, E)$ over a
field $F$, given by
$p(x_1, \dots, x_n) = \prod_{j} \sum_{i \in E_j} a_{j, i} x_i$
with $a_{j, i} \neq 0$ for all $i \in E_j$. -/
noncomputable def hypergraphPoly {n m : ℕ} {F : Type*} [CommRing F]
    (E : Fin m → Finset (Fin n)) (a : Fin m → Fin n → F) :
    MvPolynomial (Fin n) F :=
  ∏ j : Fin m, ∑ i ∈ E j, C (a j i) * X i

/-- The **edge density** of a finite (multi)hypergraph $H = (\mathrm{Fin}\, n, E)$:
$$\mathrm{ed}(H) = \max_{\emptyset \neq X \subseteq \mathrm{Fin}\, n} \frac{|\{j : E_j \subseteq X\}|}{|X|}$$
(taken to be $0$ when $n = 0$). -/
noncomputable def edgeDensity {n m : ℕ} (E : Fin m → Finset (Fin n)) : ℝ :=
  if h : ((Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty).Nonempty then
    ((Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty).sup' h fun X =>
      ((Finset.univ.filter fun j : Fin m => E j ⊆ X).card : ℝ) / (X.card : ℝ)
  else 0

/--
**Anholcer–Bosek–Gutowski–Lasoń–Przybyło–Serra–Vena–Zając Conjecture 4** (arXiv:2501.00157):
For every finite (multi)hypergraph $H = (V, E)$ with nonempty edges and every hypergraph
polynomial $p$ of $H$ over a field $F$, the Alon–Tarsi number satisfies
$$\mathrm{AT}(p) \le 2 \cdot \lceil \mathrm{ed}(H) \rceil + 1,$$
i.e., $p$ has a monomial $\alpha \in \mathrm{supp}(p)$ with $\max_i \alpha_i + 1 \le 2 \lceil \mathrm{ed}(H) \rceil + 1$.
-/
@[category research open, AMS 5]
theorem hypergraph_alon_tarsi_conjecture {n m : ℕ} {F : Type*} [Field F]
    (E : Fin m → Finset (Fin n)) (hE : ∀ j : Fin m, (E j).Nonempty)
    (a : Fin m → Fin n → F) (ha : ∀ j : Fin m, ∀ i ∈ E j, a j i ≠ 0) :
    ∃ α ∈ (hypergraphPoly E a).support,
      Finset.univ.sup α + 1 ≤ 2 * Nat.ceil (edgeDensity E) + 1 := by
  sorry

end HypergraphAlonTarsi
