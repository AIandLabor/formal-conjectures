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
# OEIS A244743

The integer complexity $\|n\|$ of a positive integer $n$ (OEIS A005245) is the least number of
$1$'s needed to express $n$ using addition, multiplication and parentheses. OEIS A244743 lists the
smallest $n$ such that $\|n-1\| - \|n\| = k$. It is conjectured that $\|n-1\| - \|n\|$ is not
bounded, but there is no proof that A244743 is infinite or well defined.

*References:*
- [OEIS A244743](https://oeis.org/A244743)
- [OEIS A005245](https://oeis.org/A005245)
-/

@[expose] public section

namespace OeisA244743

/-- `Reachable m c` means that `m` can be built from `c` ones using addition and
multiplication, so that the integer complexity of `m` is the least such `c`. -/
inductive Reachable : ℕ → ℕ → Prop
  | one : Reachable 1 1
  | add {m n a b : ℕ} : Reachable m a → Reachable n b → Reachable (m + n) (a + b)
  | mul {m n a b : ℕ} : Reachable m a → Reachable n b → Reachable (m * n) (a + b)

/-- The integer complexity of `n`: the least number of ones from which `n` can be built using
addition and multiplication. -/
noncomputable def complexity (n : ℕ) : ℕ := sInf {c : ℕ | Reachable n c}

/--
Conjecture: the difference $\|n-1\| - \|n\|$ of consecutive integer complexities is unbounded,
i.e. for every $K$ there is some $n \ge 2$ with $\|n\| + K \le \|n - 1\|$.
-/
@[category research open, AMS 11]
theorem complexity_diff_unbounded :
    ∀ K : ℕ, ∃ n : ℕ, 2 ≤ n ∧ complexity n + K ≤ complexity (n - 1) := by
  sorry

end OeisA244743
