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
# Neutral Edge Sets in Anti-Ramsey Numbers for $k P_4 \cup t P_2$

*Reference:* Ali Ghalavand, Qing Jie, Zemin Jin, Xueliang Li, and Linshu Pan,
*On Neutral Edge Sets in Anti-Ramsey Numbers*, arXiv:2512.10676 (2025).

The *anti-Ramsey number* $\operatorname{AR}(n, G)$ of a finite graph $G$, introduced by
Erdős, Simonovits, and Sós (1975), is the maximum number of colors in an edge-coloring of the
complete graph $K_n$ that contains no rainbow copy of $G$ (a copy of $G$ whose edges all have
distinct colors). A subset of edges $S \subseteq E(G)$ is called *neutral* for
$\operatorname{AR}(n, G)$ if $\operatorname{AR}(n, G - S) = \operatorname{AR}(n, G)$.

For $G = k P_4 \cup t P_2$ (the disjoint union of $k$ paths on $4$ vertices and $t$ edges),
deleting $s$ internal edges from the $P_4$ components yields $(k - s) P_4 \cup (t + 2s) P_2$.
Ghalavand, Jie, Jin, Li, and Pan (2025) conjectured that:
1. For all $k \ge 1$, $t \ge 1$, and $n \ge 4k + 2t$, every subset of internal edges of the
   $P_4$ components is neutral (equivalently,
   $\operatorname{AR}(n, k P_4 \cup t P_2) = \operatorname{AR}(n, (2k + t) P_2)$).
2. For all $k \ge 2$, $t = 0$, and $n \ge 4k$, this neutrality fails
   (i.e. $\operatorname{AR}(n, k P_4) \ne \operatorname{AR}(n, 2k P_2)$).
-/

@[expose] public section

namespace AntiRamseyNeutralEdges

/-- An edge-coloring $c : \operatorname{Sym2}(\operatorname{Fin} n) \to \mathbb{N}$ of $K_n$
contains a *rainbow copy* of a finite simple graph $G$ on vertex type $V$ if there is an
injection $f : V \hookrightarrow \operatorname{Fin} n$ that assigns pairwise distinct colors
to distinct edges of $G$. -/
def HasRainbowCopy {V : Type*} (G : SimpleGraph V) {n : ℕ} (c : Sym2 (Fin n) → ℕ) : Prop :=
  ∃ f : V ↪ Fin n,
    ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, e₁ ≠ e₂ → c (e₁.map f) ≠ c (e₂.map f)

/-- The *anti-Ramsey number* $\operatorname{AR}(n, G)$ is the maximum number of colors used on
the edges of $K_n$ in an edge-coloring containing no rainbow copy of $G$. -/
noncomputable def antiRamseyNumber {V : Type*} (n : ℕ) (G : SimpleGraph V) : ℕ :=
  sSup {r : ℕ | ∃ c : Sym2 (Fin n) → ℕ,
    ((⊤ : SimpleGraph (Fin n)).edgeFinset.image c).card = r ∧ ¬ HasRainbowCopy G c}

/-- The graph $k P_4 \cup t P_2$: the disjoint union of $k$ copies of the $4$-vertex path $P_4$
and $t$ copies of the $2$-vertex path $P_2$ (a single edge). -/
def pathUnionGraph (k t : ℕ) : SimpleGraph ((Fin k × Fin 4) ⊕ (Fin t × Fin 2)) where
  Adj u v :=
    match u, v with
    | Sum.inl (i, a), Sum.inl (j, b) => i = j ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)
    | Sum.inr (i, a), Sum.inr (j, b) => i = j ∧ a ≠ b
    | _, _ => False
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp_all [or_comm, eq_comm]⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl p => rcases h with ⟨_, h1 | h2⟩ <;> omega
    | inr p => exact h.2 rfl⟩

/--
**Anti-Ramsey Neutrality Conjecture for $k P_4 \cup t P_2$ (positive case)**
(Ghalavand, Jie, Jin, Li, and Pan, arXiv:2512.10676, Section 3).
For all $k \ge 1$, $t \ge 1$, and $n \ge 4k + 2t$, deleting any number $s \le k$ of internal
edges from the $P_4$ components does not change the anti-Ramsey number:
$$\operatorname{AR}(n, k P_4 \cup t P_2) = \operatorname{AR}(n, (k - s) P_4 \cup (t + 2s) P_2).$$
-/
@[category research open, AMS 5]
theorem antiRamsey_neutral_pos (k t n s : ℕ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hn : 4 * k + 2 * t ≤ n) (hs : s ≤ k) :
    antiRamseyNumber n (pathUnionGraph k t) =
      antiRamseyNumber n (pathUnionGraph (k - s) (t + 2 * s)) := by
  sorry

/--
**Anti-Ramsey Non-Neutrality Conjecture for $k P_4$ ($t = 0$)**
(Ghalavand, Jie, Jin, Li, and Pan, arXiv:2512.10676, Section 3).
For all $k \ge 2$ and $n \ge 4k$, the set of all internal edges of $k P_4$ is not neutral for
the anti-Ramsey number:
$$\operatorname{AR}(n, k P_4) \ne \operatorname{AR}(n, 2k P_2).$$
-/
@[category research open, AMS 5]
theorem antiRamsey_non_neutral_zero (k n : ℕ)
    (hk : 2 ≤ k) (hn : 4 * k ≤ n) :
    antiRamseyNumber n (pathUnionGraph k 0) ≠
      antiRamseyNumber n (pathUnionGraph 0 (2 * k)) := by
  sorry

end AntiRamseyNeutralEdges
