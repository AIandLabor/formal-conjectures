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
# Kourovka Notebook Problem 9.1

*References:*
- *Unsolved Problems in Group Theory. The Kourovka Notebook*, 20th ed. (2022–2026), Problem 9.1
  (R. B. J. T. Allenby, 9th Issue, 1984).
-/

@[expose] public section

namespace Kourovka9_1

/-- A group $G$ is **potent** if for every $x \in G$ and every positive integer $n$ dividing the
order of $x$ (where every positive integer divides $\infty$, matching `orderOf x = 0` in `ℕ`),
there exists a finite quotient $G / N$ in which the image of $x$ has order precisely $n$. -/
def IsPotent (G : Type*) [Group G] : Prop :=
  ∀ (x : G) (n : ℕ), 0 < n → n ∣ orderOf x →
    ∃ (N : Subgroup G) (_ : N.Normal),
      Finite (G ⧸ N) ∧ orderOf (QuotientGroup.mk (s := N) x) = n

/--
**Kourovka Notebook Problem 9.1** (R. B. J. T. Allenby, 1984):
Is the free product $G * H$ of two potent groups $G$ and $H$ again potent?
-/
@[category research open, question, AMS 20]
theorem kourovka_9_1 (G H : Type*) [Group G] [Group H]
    (hG : IsPotent G) (hH : IsPotent H) :
    IsPotent (Monoid.Coprod G H) := by
  sorry

end Kourovka9_1
