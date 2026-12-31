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
# Factorization of Schubert Polynomials into Elementary Symmetric Polynomials

*Reference:* Oma Makhija, *Schubert polynomials and elementary symmetric products*,
arXiv:2511.15920 (2025), Section 1.7.

A permutation $w \in S_n$ has an associated *Schubert polynomial*
$\mathfrak{S}_w \in \mathbb{Z}[x_1, \dots, x_n]$, defined recursively from the longest
permutation $w_0$ via $\mathfrak{S}_{w_0} = x_1^{n-1} x_2^{n-2} \cdots x_{n-1}$ and
$\mathfrak{S}_w = \partial_i(\mathfrak{S}_{w s_i})$ whenever $w(i) < w(i+1)$, where
$\partial_i(f) = \frac{f - s_i \cdot f}{x_i - x_{i+1}}$ is the $i$-th divided difference
operator.

Makhija (2025) conjectured that $\mathfrak{S}_w$ factors as a product of elementary symmetric
polynomials in initial variable sets,
$$\mathfrak{S}_w = \prod_{t=1}^{r} e_{b_t}(x_1, \dots, x_{a_t}) \qquad (1 \le b_t \le a_t \le n),$$
if and only if $w$ avoids the four permutation patterns $1432$, $1423$, $4132$, and $3142$.
-/

@[expose] public section

namespace SchubertElementaryProduct

open MvPolynomial

/-- The $i$-th divided difference operator $\partial_i(f) = (f - s_i \cdot f) / (x_i - x_{i+1})$
on $\mathbb{Z}[x_0, \dots, x_{n-1}]$. Since $f - s_i \cdot f$ is always divisible by
$x_i - x_{i+1}$ in the integral domain $\mathbb{Z}[x_0, \dots, x_{n-1}]$, the quotient $g$ is
unique. -/
noncomputable def dividedDiff {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) : MvPolynomial (Fin n) ℤ := by
  classical
  let j : Fin n := ⟨i.val + 1, hi⟩
  exact if h : ∃ g : MvPolynomial (Fin n) ℤ,
      (X i - X j) * g = f - rename (Equiv.swap i j) f then
    h.choose
  else 0

/-- The number of non-inversions of a permutation $w \in S_n$: pairs $(a, b)$ with $a < b$ and
$w(a) < w(b)$. This equals $\binom{n}{2} - \ell(w)$ and strictly decreases when composing $w$ on
the right with an adjacent transposition $s_i$ at an ascent $w(i) < w(i+1)$. -/
def nonInvCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.1 < w p.2).card

/-- The *Schubert polynomial* $\mathfrak{S}_w \in \mathbb{Z}[x_0, \dots, x_{n-1}]$ of a
permutation $w \in S_n$, defined by downward induction on the Coxeter length via divided
difference operators from the longest permutation $w_0$ with
$\mathfrak{S}_{w_0} = \prod_{i=0}^{n-1} x_i^{n - 1 - i}$. -/
noncomputable def schubertPoly {n : ℕ} (w : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) ℤ :=
  if h : ∃ i : Fin n, ∃ hi : i.val + 1 < n, w i < w ⟨i.val + 1, hi⟩ then
    let i := h.choose
    let hi := h.choose_spec.choose
    dividedDiff i hi (schubertPoly (w * Equiv.swap i ⟨i.val + 1, hi⟩))
  else
    ∏ i : Fin n, X i ^ (n - 1 - i.val)
termination_by nonInvCount w
decreasing_by
  classical
  set i := h.choose
  set hi := h.choose_spec.choose
  have hasc : w i < w ⟨i.val + 1, hi⟩ := h.choose_spec.choose_spec
  set j : Fin n := ⟨i.val + 1, hi⟩
  have hjval : j.val = i.val + 1 := rfl
  set s := Equiv.swap i j
  set A := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ (w * s) p.1 < (w * s) p.2
  set B := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.1 < w p.2
  have hlt_ij : i < j := by show i.val < j.val; omega
  have hmem_B : (i, j) ∈ B := by simp [B, hlt_ij, hasc]
  have hmap : A.image (fun p => (s p.1, s p.2)) ⊆ B.erase (i, j) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨a, b⟩, hab, rfl⟩
    have hab' : a < b ∧ w (s a) < w (s b) := (Finset.mem_filter.mp hab).2
    have hnot_ij : ¬ (a = i ∧ b = j) := by
      rintro ⟨rfl, rfl⟩
      have : w j < w i := by simpa [s] using hab'.2
      exact lt_asymm hasc this
    have hnot_ji : ¬ (a = j ∧ b = i) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hlt_ij hab'.1
    have hlt_sab : s a < s b := by
      by_cases hai : a = i
      · have hbj : b ≠ j := fun h => hnot_ij ⟨hai, h⟩
        have hbi : b ≠ i := fun h => ne_of_gt hab'.1 (h.trans hai.symm)
        rw [hai, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbi hbj]
        have _h1 : i.val < b.val := hai ▸ hab'.1
        have h2 : j.val ≠ b.val := fun h => hbj (Fin.ext h.symm)
        show j.val < b.val; omega
      · by_cases haj : a = j
        · have hbi : b ≠ i := fun h => hnot_ji ⟨haj, h⟩
          have hbj : b ≠ j := fun h => ne_of_gt hab'.1 (h.trans haj.symm)
          rw [haj, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbi hbj]
          exact lt_trans hlt_ij (haj ▸ hab'.1)
        · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
          by_cases hbi : b = i
          · rw [hbi, Equiv.swap_apply_left]
            exact lt_trans (hbi ▸ hab'.1) hlt_ij
          · by_cases hbj : b = j
            · rw [hbj, Equiv.swap_apply_right]
              have _h1 : a.val < j.val := hbj ▸ hab'.1
              have h2 : a.val ≠ i.val := fun h => hai (Fin.ext h)
              show a.val < i.val; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hbi hbj]
              exact hab'.1
    have hne_pair : (s a, s b) ≠ (i, j) := by
      intro heq
      have h1 : s a = i := congrArg Prod.fst heq
      have h2 : s b = j := congrArg Prod.snd heq
      have ha : a = j := by simpa [s] using congrArg s h1
      have hb : b = i := by simpa [s] using congrArg s h2
      exact hnot_ji ⟨ha, hb⟩
    exact Finset.mem_erase.mpr ⟨hne_pair, by simp [B, hlt_sab, hab'.2]⟩
  have hinj : Function.Injective (fun p : Fin n × Fin n => (s p.1, s p.2)) :=
    fun _ _ h => Prod.ext (s.injective (congrArg Prod.fst h)) (s.injective (congrArg Prod.snd h))
  show A.card < B.card
  calc A.card = (A.image (fun p => (s p.1, s p.2))).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (B.erase (i, j)).card := Finset.card_le_card hmap
    _ < B.card := Finset.card_erase_lt_of_mem hmem_B

/-- The $b$-th elementary symmetric polynomial in the first $a$ variables
$e_b(x_0, \dots, x_{a-1}) \in \mathbb{Z}[x_0, \dots, x_{n-1}]$. -/
noncomputable def elemSymmInit {n : ℕ} (a b : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ S ∈ (Finset.univ.filter fun i : Fin n => i.val < a).powersetCard b,
    ∏ i ∈ S, X i

/-- A permutation $w \in S_n$ *contains* the pattern $p : \operatorname{Fin} k \to \operatorname{Fin} k$
if there is a strictly increasing embedding $f : \operatorname{Fin} k \hookrightarrow_o \operatorname{Fin} n$
such that $w(f(0)), \dots, w(f(k-1))$ have the same relative order as $p(0), \dots, p(k-1)$. -/
def ContainsPattern {n k : ℕ} (w : Equiv.Perm (Fin n)) (p : Fin k → Fin k) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ a b : Fin k, p a < p b ↔ w (f a) < w (f b)

/--
**Makhija's Conjecture** (arXiv:2511.15920, Section 1.7).
For any $n$ and any permutation $w \in S_n$, the Schubert polynomial $\mathfrak{S}_w$ factors as
a product of elementary symmetric polynomials $e_{b_t}(x_1, \dots, x_{a_t})$ with
$1 \le b_t \le a_t \le n$ if and only if $w$ avoids the four patterns $1432$, $1423$, $4132$,
and $3142$.
-/
@[category research open, AMS 5]
theorem schubert_elementary_product_conjecture (n : ℕ) (w : Equiv.Perm (Fin n)) :
    (∃ factors : List (ℕ × ℕ),
      (∀ p ∈ factors, 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ n) ∧
      schubertPoly w = (factors.map fun p => elemSymmInit p.1 p.2).prod) ↔
    (¬ ContainsPattern w ![0, 3, 2, 1] ∧
     ¬ ContainsPattern w ![0, 3, 1, 2] ∧
     ¬ ContainsPattern w ![3, 0, 2, 1] ∧
     ¬ ContainsPattern w ![2, 0, 3, 1]) := by
  sorry

end SchubertElementaryProduct
