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
# Kourovka Notebook Problem 8.86

*References:*
- *Unsolved Problems in Group Theory. The Kourovka Notebook*, 20th ed. (2022–2026), Problem 8.86
  (V. S. Charin, 8th Issue, 1982).
-/

@[expose] public section

namespace Kourovka8_86

/-- A group $G$ is **locally nilpotent** if every finitely generated subgroup of $G$ is nilpotent. -/
def IsLocallyNilpotent (G : Type*) [Group G] : Prop :=
  ∀ S : Finset G, Group.IsNilpotent (Subgroup.closure (S : Set G))

/--
**Kourovka Notebook Problem 8.86** (V. S. Charin, 1982):
Suppose that $G$ is a non-compact locally compact (Hausdorff) locally nilpotent topological group
such that every proper closed subgroup of $G$ is compact. Must $G$ be abelian?
-/
@[category research open, question, AMS 20 22]
theorem kourovka_8_86 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]
    (hln : IsLocallyNilpotent G)
    (hnc : ¬ CompactSpace G)
    (hproper : ∀ H : Subgroup G, H ≠ ⊤ → IsClosed (H : Set G) → IsCompact (H : Set G)) :
    ∀ x y : G, x * y = y * x := by
  sorry

end Kourovka8_86
