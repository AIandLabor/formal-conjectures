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
# Normality Conjecture for Minimal and Maximal Words in Rational Base Number Systems

*Reference:* Mélodie Andrieu, Shalom Eliahou, and Léo Vivion,
*A Normality Conjecture on Rational Base Number Systems*, arXiv:2510.11723 (2025/2026),
Conjecture 1.2.

For coprime integers $p > q \ge 1$, the *rational base $p/q$ expansion* of a nonnegative integer
$n$ is produced by the Modified Division Algorithm: for $n = 0$ it is the empty word $\epsilon$,
and for $n > 0$ it appends $(q n) \bmod p$ to the expansion of $\lfloor q n / p \rfloor$.
Let $\mathcal{L}_{p/q}$ denote the set of all such integer expansions.

For a seed $u \in \mathcal{L}_{p/q}$, the *minimal word* $\mathtt{wmin}_{p/q}(u)$ (resp.
*maximal word* $\mathtt{wmax}_{p/q}(u)$) is the unique infinite word whose prefix of every length
$l$ is the lexicographically smallest (resp. largest) word $v$ of length $l$ such that
$u v \in \mathcal{L}_{p/q}$.

Andrieu, Eliahou, and Vivion conjectured (Conjecture 1.2) that:
1. For every $u \in \mathcal{L}_{p/q}$, $\mathtt{wmax}_{p/q}(u)$ is normal over the
   subalphabet $\{p - q, \dots, p - 1\}$.
2. For every nonempty $u \in \mathcal{L}_{p/q}$, $\mathtt{wmin}_{p/q}(u)$ is normal over the
   subalphabet $\{0, \dots, q - 1\}$.
-/

@[expose] public section

namespace RationalBaseNormality

/-- The rational base $p/q$ expansion of $n \in \mathbb{N}$ (for $p > q \ge 1$), computed by the
Modified Division Algorithm: $0 \mapsto []$, and $n > 0 \mapsto \mathrm{exp}(\lfloor q n / p \rfloor)
\mathbin{++} [(q n) \bmod p]$. -/
def rationalBaseExp (p q : ℕ) (hpq : q < p) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    have hlt : q * (n + 1) / p < n + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (n + 1) p]
      exact Nat.mul_lt_mul_of_pos_right hpq (Nat.succ_pos n)
    rationalBaseExp p q hpq (q * (n + 1) / p) ++ [(q * (n + 1)) % p]
termination_by n => n

/-- Membership in the language $\mathcal{L}_{p/q}$ of rational base $p/q$ expansions of
nonnegative integers. -/
def InRationalBaseLang (p q : ℕ) (hpq : q < p) (u : List ℕ) : Prop :=
  ∃ n : ℕ, rationalBaseExp p q hpq n = u

/-- An infinite word $w : \mathbb{N} \to \mathbb{N}$ is the *minimal word* $\mathtt{wmin}_{p/q}(u)$
with seed $u$ if for every $l \in \mathbb{N}$, its length-$l$ prefix is lexicographically minimal
among all words $v$ of length $l$ such that $u v \in \mathcal{L}_{p/q}$. -/
def IsMinimalWord (p q : ℕ) (hpq : q < p) (u : List ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ l : ℕ,
    let pref := List.ofFn fun i : Fin l => w i.val
    InRationalBaseLang p q hpq (u ++ pref) ∧
    ∀ v : List ℕ, v.length = l → InRationalBaseLang p q hpq (u ++ v) → pref ≤ v

/-- An infinite word $w : \mathbb{N} \to \mathbb{N}$ is the *maximal word* $\mathtt{wmax}_{p/q}(u)$
with seed $u$ if for every $l \in \mathbb{N}$, its length-$l$ prefix is lexicographically maximal
among all words $v$ of length $l$ such that $u v \in \mathcal{L}_{p/q}$. -/
def IsMaximalWord (p q : ℕ) (hpq : q < p) (u : List ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ l : ℕ,
    let pref := List.ofFn fun i : Fin l => w i.val
    InRationalBaseLang p q hpq (u ++ pref) ∧
    ∀ v : List ℕ, v.length = l → InRationalBaseLang p q hpq (u ++ v) → v ≤ pref

/-- An infinite word $w : \mathbb{N} \to \mathbb{N}$ is *normal* over a finite alphabet
$A \subseteq \mathbb{N}$ if all its letters lie in $A$ and every nonempty finite word $v$ over $A$
occurs in $w$ with asymptotic frequency $|A|^{-|v|}$. -/
def IsNormalOver (A : Finset ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ i : ℕ, w i ∈ A) ∧
  ∀ v : List ℕ, v ≠ [] → (∀ a ∈ v, a ∈ A) →
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter fun i =>
          List.ofFn (fun j : Fin v.length => w (i + j.val)) = v).card : ℝ) / (N : ℝ))
      Filter.atTop
      (nhds (1 / (A.card : ℝ) ^ v.length))

/--
**Andrieu–Eliahou–Vivion Normality Conjecture (maximal words)**
(arXiv:2510.11723, Conjecture 1.2, Part 1).
For all coprime integers $p > q \ge 1$ and every $u \in \mathcal{L}_{p/q}$, the maximal infinite
word $\mathtt{wmax}_{p/q}(u)$ is normal over $\{p - q, \dots, p - 1\}$.
-/
@[category research open, AMS 11]
theorem rational_base_wmax_normal (p q : ℕ) (hq : 1 ≤ q) (hpq : q < p) (hcop : Nat.Coprime p q)
    (u : List ℕ) (hu : InRationalBaseLang p q hpq u)
    (w : ℕ → ℕ) (hw : IsMaximalWord p q hpq u w) :
    IsNormalOver (Finset.Ico (p - q) p) w := by
  sorry

/--
**Andrieu–Eliahou–Vivion Normality Conjecture (minimal words)**
(arXiv:2510.11723, Conjecture 1.2, Part 2).
For all coprime integers $p > q \ge 1$ and every nonempty $u \in \mathcal{L}_{p/q}$, the minimal
infinite word $\mathtt{wmin}_{p/q}(u)$ is normal over $\{0, \dots, q - 1\}$.
-/
@[category research open, AMS 11]
theorem rational_base_wmin_normal (p q : ℕ) (hq : 1 ≤ q) (hpq : q < p) (hcop : Nat.Coprime p q)
    (u : List ℕ) (hu : InRationalBaseLang p q hpq u) (hne : u ≠ [])
    (w : ℕ → ℕ) (hw : IsMinimalWord p q hpq u w) :
    IsNormalOver (Finset.range q) w := by
  sorry

end RationalBaseNormality
