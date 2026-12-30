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
# OEIS A006946

OEIS A006946 is the independence number of the binary de Bruijn graph of order $n$.
Vertices are binary words of length $n$, and there is an edge from $u$ to $v$ when $v$
is obtained by dropping the first symbol of $u$ and appending one symbol.

Pontus von Brömssen conjectured that the Lichiardopol upper bounds are equalities for
every $n$: if $n$ is odd then $a(n) = 2^{n-1} - A000031(n)/2 + 1$, and if $n$ is even
then $a(n) = 2^{n-1} - A000031(n+1)/4 + 1$, where A000031 counts binary necklaces.

*References:*
- [OEIS A006946](https://oeis.org/A006946)
-/

@[expose] public section

namespace OeisA006946

/-- A binary word of length `n`. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- There is a de Bruijn edge from `u` to `v` when `v` is `u` shifted left by one place,
with an arbitrary new last symbol. -/
def HasEdge {n : ℕ} (u v : Word n) : Prop :=
  ∀ i : Fin n, ∀ h : i.val + 1 < n, v i = u ⟨i.val + 1, h⟩

/-- A set of words is independent when no two distinct members are joined by a de Bruijn
edge. Loops are ignored, matching the OEIS values. -/
def IsIndependent {n : ℕ} (S : Finset (Word n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ HasEdge u v

/-- The independence number of the binary de Bruijn graph of order `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset (Word n), IsIndependent S ∧ S.card = k}

/-- The number of binary necklaces of length `n`, OEIS A000031. -/
def necklaces (n : ℕ) : ℕ :=
  if n = 0 then 1 else
    (∑ d ∈ n.divisors, Nat.totient d * 2 ^ (n / d)) / n

/-- von Brömssen's conjecture: the independence number attains the Lichiardopol bound.
The displayed equalities are cleared of division. -/
@[category research open, AMS 5]
theorem independence_equals_bound :
    ∀ n : ℕ, 1 ≤ n →
      (Odd n → 2 * a n + necklaces n = 2 ^ n + 2) ∧
      (Even n → 4 * a n + necklaces (n + 1) = 2 ^ (n + 1) + 4) := by
  sorry

end OeisA006946
