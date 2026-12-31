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
# Kourovka Notebook Problem 5.67

*References:*
- *Unsolved Problems in Group Theory. The Kourovka Notebook*, 20th ed. (2022–2026), Problem 5.67
  (V. P. Shunkov, 5th Issue, 1976).
-/

@[expose] public section

namespace Kourovka5_67

/-- A group $G$ is **periodic** (torsion) if every element has finite order. -/
def IsPeriodic (G : Type*) [Group G] : Prop :=
  ∀ g : G, IsOfFinOrder g

/-- A group $G$ is **residually finite** if for every nontrivial element $g \neq 1$ there exists
a normal subgroup $N \trianglelefteq G$ of finite index with $g \notin N$. -/
def IsResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), Finite (G ⧸ N) ∧ g ∉ N

/-- A group $G$ satisfies the **weak minimum condition for subgroups** ($\mathrm{Min}$-$\infty$)
if there is no infinite descending chain $H_0 > H_1 > H_2 > \cdots$ of subgroups of $G$ in which
every index $[H_n : H_{n+1}]$ is infinite. -/
def SatisfiesWeakMinCond (G : Type*) [Group G] : Prop :=
  ¬ ∃ H : ℕ → Subgroup G, ∀ n : ℕ,
    H (n + 1) < H n ∧ Infinite (H n ⧸ (H (n + 1)).subgroupOf (H n))

/--
**Kourovka Notebook Problem 5.67** (V. P. Shunkov, 1976):
Is every periodic residually finite group satisfying the weak minimum condition for subgroups
finite?
-/
@[category research open, question, AMS 20]
theorem kourovka_5_67 (G : Type*) [Group G]
    (hper : IsPeriodic G)
    (hrf : IsResiduallyFinite G)
    (hmin : SatisfiesWeakMinCond G) :
    Finite G := by
  sorry

end Kourovka5_67
