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
# Kourovka Notebook Problem 19.90(c)

A *skew brace* is a set `B` equipped with two group operations `+` (not necessarily abelian)
and `·` satisfying the compatibility law `a * (b + c) = a * b - a + a * c` for all
`a, b, c ∈ B`.

Smoktunowicz and Vendramin asked whether there exists a finite skew brace whose additive group
is soluble and whose multiplicative group is non-soluble. Parts (a), (b), and (d) of Problem 19.90
have been resolved, while part (c) remains open in the 21st edition of the Kourovka Notebook.

*References:*
* [Kourovka Notebook, Issue 21 (2026), Problem 19.90(c)](https://arxiv.org/abs/1401.0300)
* [SV18] Smoktunowicz, A., Vendramin, L. (2018). "On skew braces." *J. Comb. Algebra* 2(1),
  pp. 47--86.
-/

@[expose] public section

namespace Kourovka.«19_90c»

/-- A **skew brace** on a type `B` consists of an additive (not necessarily abelian) group
structure and a multiplicative group structure satisfying `a * (b + c) = a * b - a + a * c`. -/
class SkewBrace (B : Type*) extends AddGroup B, Group B where
  skew_left_distrib : ∀ a b c : B, a * (b + c) = a * b - a + a * c

/-- The one-element type carries a trivial skew brace structure. -/
instance : SkewBrace Unit where
  skew_left_distrib _ _ _ := rfl

/-- In any skew brace, `1 = 0` (the multiplicative and additive identities coincide). -/
@[category API, AMS 20]
theorem one_eq_zero {B : Type*} [SkewBrace B] : (1 : B) = 0 := by
  have h := SkewBrace.skew_left_distrib (B := B) 1 0 0
  simp only [add_zero, one_mul, sub_eq_add_neg] at h
  have h1 : (0 : B) + 0 = (0 : B) + -1 + 0 := by simpa using h
  simp only [add_zero, zero_add] at h1
  exact neg_eq_zero.mp h1.symm

/-- `Unit` is a finite skew brace with soluble additive and multiplicative groups. -/
@[category test, AMS 20]
theorem unit_skewBrace_solvable :
    Group.IsSolvable (Multiplicative Unit) ∧ Group.IsSolvable Unit :=
  ⟨⟨⟨1, Subsingleton.elim _ _⟩⟩, ⟨⟨1, Subsingleton.elim _ _⟩⟩⟩

/--
**Kourovka Notebook Problem 19.90(c) (A. Smoktunowicz, L. Vendramin).**

Is there a finite skew brace with soluble additive group and non-soluble multiplicative group?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_90c :
    ∃ (B : Type) (_ : Fintype B) (_ : SkewBrace B),
      Group.IsSolvable (Multiplicative B) ∧ ¬ Group.IsSolvable B := by
  sorry

end Kourovka.«19_90c»
