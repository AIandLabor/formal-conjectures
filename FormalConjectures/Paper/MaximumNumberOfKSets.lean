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
# The maximum number of k-sets

A (k)-set of a finite planar point set (P) is a (k)-element subset that is the
intersection of (P) with an open half-plane. What is the maximum number of (k)-sets
of an (n)-point set?

For (n) points in general position and (1 \le k \le n/2), Dey proved the upper bound
(O(n k^{1/3})), and Tóth proved the lower bound (n e^{\Omega(\sqrt{\log k})}). A December 2026
preprint of Gu claims the stronger upper bound (O_\varepsilon(n k^\varepsilon)) for every (\varepsilon > 0).
The exact maximum remains open.

*References:*
* [TOPP 7](https://topp.openproblem.net/p7), (k)-sets.
-/

@[expose] public section

namespace MaximumNumberOfKSets

abbrev Pt := ℝ × ℝ

/-- Twice the signed area of the triangle with vertices (p,q,r). -/
def orient (p q r : Pt) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- (S) is a (k)-set of (P): it has (k) points and is cut off by an open half-plane. -/
def IsKSet (P S : Finset Pt) (k : ℕ) : Prop :=
  S ⊆ P ∧ S.card = k ∧
    ∃ a b : Pt, a ≠ b ∧
      S = P.filter fun r => 0 < orient a b r

open scoped Classical in
/-- The (k)-sets of (P). -/
noncomputable def kSets (P : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  P.powerset.filter fun S => IsKSet P S k

/-- The maximum number of (k)-sets of an (n)-point planar set. -/
noncomputable def maxKSets (n k : ℕ) : ℕ :=
  sSup {m | ∃ P : Finset Pt, P.card = n ∧ (kSets P k).card = m}

/-- The maximum number of (k)-sets. -/
noncomputable def maximum_number_of_k_sets.answer (n k : ℕ) : ℕ := sorry

/--
**The maximum number of (k)-sets.**

What is the maximum number of (k)-sets of an (n)-point set in the plane?
-/
@[category research open, question value, AMS 52]
theorem maximum_number_of_k_sets (n k : ℕ) :
    maxKSets n k = maximum_number_of_k_sets.answer n k := by
  sorry

/-- The empty set is a (0)-set of itself, cut off by a half-plane containing none of its points. -/
@[category test, AMS 52]
theorem empty_is_zero_set : IsKSet (∅ : Finset Pt) ∅ 0 := by
  refine ⟨by simp, by simp, (0, 0), (1, 0), by simp, ?_⟩
  simp

/-- A (k)-set is a subset of the ambient set. -/
@[category test, AMS 52]
theorem kSet_subset {P S : Finset Pt} {k : ℕ} (h : IsKSet P S k) : S ⊆ P :=
  h.1

/-- A (k)-set has (k) points. -/
@[category test, AMS 52]
theorem kSet_card {P S : Finset Pt} {k : ℕ} (h : IsKSet P S k) : S.card = k :=
  h.2.1

/-- There are at most (2^n) subsets of an (n)-point set, hence at most (2^n) (k)-sets. -/
@[category test, AMS 52]
theorem kSets_card_le_powerset (P : Finset Pt) (k : ℕ) :
    (kSets P k).card ≤ 2 ^ P.card := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset P)

end MaximumNumberOfKSets
