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
# Gurvich–Naumova Conjecture on 3-Good Partitions of $\{1, \dots, n\}$

*References:*
- Vladimir Gurvich and Mariya Naumova, *On partitioning the set $[n] = \{1, \dots, n\}$ into
  subsets of size at most $m$ such that all sums are powers of $m$*, arXiv:2508.00946
  (2025/2026), Conjecture 1.
-/

@[expose] public section

namespace ThreeGoodPartition

/-- A collection `P` of finite subsets of `ℕ` is an **$m$-good partition** of
$[n] = \{1, \dots, n\}$ if it partitions $\{1, \dots, n\}$ into nonempty pairwise disjoint
subsets, each of size at most $m$, such that the sum of the elements in each part is a power
of $m$ (including $m^0 = 1$). -/
def IsGoodPartition (m n : ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
  P.biUnion id = Finset.Icc 1 n ∧
  ∀ S ∈ P, S.Nonempty ∧ S.card ≤ m ∧ ∃ k : ℕ, S.sum id = m ^ k

/--
**Gurvich–Naumova Conjecture 1** (arXiv:2508.00946):
For every positive integer $n$, there exists a $3$-good partition of $\{1, \dots, n\}$: a
partition into subsets of size at most $3$ such that the sum of each subset is a power of $3$.
-/
@[category research open, AMS 5 11]
theorem three_good_partition_exists (n : ℕ) (hn : 0 < n) :
    ∃ P : Finset (Finset ℕ), IsGoodPartition 3 n P := by
  sorry

end ThreeGoodPartition
