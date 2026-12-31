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
# Kourovka Problem 16.97

G. Traustason asked whether a torsion-free group in which every subgroup is subnormal of defect
at most `n` must be nilpotent of class at most `n`. This is known for `n < 5`.

*References:*
* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 16.97.
-/

@[expose] public section

namespace Kourovka.«16.97»

/-- `H` is subnormal of defect at most `n` when there is a chain of length at most `n`
from `H` to the whole group in which each term is normal in the next. -/
def SubnormalDefectLE {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) : Prop :=
  ∃ c : ℕ → Subgroup G,
    c 0 = H ∧ c n = ⊤ ∧
      ∀ i < n, c i ≤ c (i + 1) ∧ ((c i).subgroupOf (c (i + 1))).Normal

def TorsionFree (G : Type*) [Group G] : Prop :=
  ∀ (g : G) (k : ℕ), 0 < k → g ^ k = 1 → g = 1

/--
**Kourovka 16.97.**

If `G` is torsion-free and every subgroup is subnormal of defect at most `n`,
must `G` be nilpotent of class at most `n`?
-/
@[category research open, question, AMS 20]
theorem kourovka_16_97 :
    ∀ (n : ℕ) (G : Type) [Group G],
      TorsionFree G → (∀ H : Subgroup G, SubnormalDefectLE H n) →
        Group.nilpotencyClass G ≤ n := by
  sorry

/-- The whole group is subnormal of defect zero. -/
@[category test, AMS 20]
theorem top_defect_zero (G : Type*) [Group G] : SubnormalDefectLE (⊤ : Subgroup G) 0 := by
  refine ⟨fun _ => ⊤, rfl, rfl, ?_⟩
  intro i hi
  exact (Nat.not_lt_zero i hi).elim

/-- The trivial group is torsion-free. -/
@[category test, AMS 20]
theorem punit_torsionFree : TorsionFree PUnit := by
  intro g k hk hg
  exact Subsingleton.elim _ _

/-- A normal subgroup is subnormal of defect at most one. -/
@[category test, AMS 20]
theorem normal_defect_one {G : Type*} [Group G] (H : Subgroup G) (hH : H.Normal) :
    SubnormalDefectLE H 1 := by
  refine ⟨fun i => if i = 0 then H else ⊤, by simp, by simp, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst this
  constructor
  · simp
  · simp
    exact hH.subgroupOf ⊤

/-- Nilpotency class is zero for the trivial group? The identity has finite order one. -/
@[category test, AMS 20]
theorem one_pow_eq_one (G : Type*) [Group G] (k : ℕ) : (1 : G) ^ k = 1 :=
  one_pow k

end Kourovka.«16.97»
