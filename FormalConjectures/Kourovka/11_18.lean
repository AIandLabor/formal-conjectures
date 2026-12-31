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
# Kourovka Notebook Problem 11.18

*References:*
- *Unsolved Problems in Group Theory. The Kourovka Notebook*, 20th ed. (2022–2026), Problem 11.18
  (R. Brandl, 11th Issue, 1990).
- R. Brandl and J. S. Wilson, *Characterization of finite soluble groups by laws in a small number
  of variables*, J. Algebra **116** (1988), 334–341.
-/

@[expose] public section

namespace Kourovka11_18

/-- The left-normed iterated commutator $[x, {}_n y]$ in a group, defined by
$[x, {}_0 y] = x$ and $[x, {}_{n+1} y] = [[x, {}_n y], y]$, using the Kourovka Notebook
commutator convention $[u, v] = u^{-1} v^{-1} u v$. -/
def iteratedComm {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | n + 1 =>
    let u := iteratedComm x y n
    u⁻¹ * y⁻¹ * u * y

/-- Brandl's two-generator group
$G(a, b) = \langle x, y \mid x = [x, {}_a y],\, y = [y, {}_b x] \rangle$
for positive integers $a, b$. -/
abbrev BrandlGroup (a b : ℕ) : Type :=
  PresentedGroup
    ({ (FreeGroup.of (0 : Fin 2))⁻¹ *
          iteratedComm (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (1 : Fin 2)) a,
       (FreeGroup.of (1 : Fin 2))⁻¹ *
          iteratedComm (FreeGroup.of (1 : Fin 2)) (FreeGroup.of (0 : Fin 2)) b } :
      Set (FreeGroup (Fin 2)))

/--
**Kourovka Notebook Problem 11.18** (R. Brandl, 1990):
Let $G(a, b) = \langle x, y \mid x = [x, {}_a y],\, y = [y, {}_b x] \rangle$, where
$[x, {}_1 y] = [x, y]$ and $[x, {}_{i+1} y] = [[x, {}_i y], y]$.
Is $G(a, b)$ finite for all positive integers $a$ and $b$?

(It is known that $G(1, b) = 1$ and $G(2, 2) = 1$; nothing is known about $G(2, 3)$.)
-/
@[category research open, question, AMS 20]
theorem kourovka_11_18 :
    ∀ a b : ℕ, 0 < a → 0 < b → Finite (BrandlGroup a b) := by
  sorry

end Kourovka11_18
