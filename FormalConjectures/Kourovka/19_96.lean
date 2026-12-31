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
# Kourovka Problem 19.96

Let $M$ be a free metabelian group of finite rank $r \geqslant 2$, and let $P$ be the set of its
primitive elements. An element of a relatively free group is primitive if it belongs to some basis.

E. I. Timoshenko asked:
(a) Is $P$ a first-order definable set?
(b) Is the set of bases of $M$ a first-order definable set?

The free metabelian group of rank $r$ is $F_r / F_r''$, as in the formalization of Kourovka 11.87.
First-order definability is taken in the language of groups, with parameters allowed, which is the
usual model-theoretic meaning.

*References:*
* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 19.96.
-/

@[expose] public section

namespace Kourovka.«19.96»

open FirstOrder FirstOrder.Language

/-- Function symbols of the language of groups: identity, inversion, and multiplication. -/
inductive GroupFunc : ℕ → Type
  | one : GroupFunc 0
  | inv : GroupFunc 1
  | mul : GroupFunc 2
  deriving DecidableEq

/-- The first-order language of groups. -/
def Language.group : Language :=
  { Functions := GroupFunc
    Relations := fun _ => Empty }

/-- The group operations interpret the language of groups. -/
instance groupStructure (G : Type*) [Group G] : Language.group.Structure G where
  funMap := fun {n} f v =>
    match n, f with
    | 0, .one => 1
    | 1, .inv => (v 0)⁻¹
    | 2, .mul => v 0 * v 1
  RelMap := fun {_} r => Empty.elim r

/-- The free metabelian group of rank $r$. -/
abbrev FreeMetabelian (r : ℕ) :=
  FreeGroup (Fin r) ⧸ Subgroup.derivedSeries (FreeGroup (Fin r)) 2

/-- A tuple is a basis when it is the image of the free generating set under an automorphism. -/
def IsBasis {r : ℕ} (v : Fin r → FreeMetabelian r) : Prop :=
  ∃ φ : MulAut (FreeMetabelian r),
    ∀ i, φ (QuotientGroup.mk (FreeGroup.of i)) = v i

/-- An element is primitive when it belongs to some basis. -/
def IsPrimitive {r : ℕ} (x : FreeMetabelian r) : Prop :=
  ∃ v : Fin r → FreeMetabelian r, IsBasis v ∧ ∃ i, v i = x

/-- The set of primitive elements. -/
def primitiveSet (r : ℕ) : Set (FreeMetabelian r) :=
  {x | IsPrimitive x}

/-- The set of bases, as tuples of length $r$. -/
def basisSet (r : ℕ) : Set (Fin r → FreeMetabelian r) :=
  {v | IsBasis v}

/-- A subset is first-order definable in the language of groups, with parameters allowed. -/
def IsDefinableSubset (M : Type*) [Language.group.Structure M] (s : Set M) : Prop :=
  (Set.univ : Set M).Definable₁ Language.group s

/-- A set of $r$-tuples is first-order definable in the language of groups, with parameters allowed. -/
def IsDefinableTupleSet (M : Type*) [Language.group.Structure M] {r : ℕ}
    (s : Set (Fin r → M)) : Prop :=
  (Set.univ : Set M).Definable Language.group s

/--
**Kourovka 19.96 (a).**
Is the set of primitive elements of a free metabelian group of finite rank $r \geqslant 2$
first-order definable?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_96a :
    ∀ r : ℕ, 2 ≤ r → IsDefinableSubset (FreeMetabelian r) (primitiveSet r) := by
  sorry

/--
**Kourovka 19.96 (b).**
Is the set of bases of a free metabelian group of finite rank $r \geqslant 2$
first-order definable?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_96b :
    ∀ r : ℕ, 2 ≤ r → IsDefinableTupleSet (FreeMetabelian r) (basisSet r) := by
  sorry

/-- The identity tuple of free generators is a basis. -/
@[category test, AMS 20]
theorem generators_isBasis (r : ℕ) :
    IsBasis (fun i : Fin r => (QuotientGroup.mk (FreeGroup.of i) : FreeMetabelian r)) := by
  refine ⟨1, ?_⟩
  intro i
  rfl

/-- Every free generator is primitive. -/
@[category test, AMS 20]
theorem generator_isPrimitive {r : ℕ} (i : Fin r) :
    IsPrimitive (QuotientGroup.mk (FreeGroup.of i) : FreeMetabelian r) := by
  refine ⟨fun j => QuotientGroup.mk (FreeGroup.of j), generators_isBasis r, i, rfl⟩

/-- The set of primitive elements is nonempty when the rank is at least 1. -/
@[category test, AMS 20]
theorem primitiveSet_nonempty {r : ℕ} (hr : 1 ≤ r) : (primitiveSet r).Nonempty := by
  refine ⟨QuotientGroup.mk (FreeGroup.of ⟨0, hr⟩), ?_⟩
  exact generator_isPrimitive _

/-- A basis is a basis tuple. -/
@[category test, AMS 20]
theorem basisSet_generators (r : ℕ) :
    (fun i : Fin r => (QuotientGroup.mk (FreeGroup.of i) : FreeMetabelian r)) ∈ basisSet r :=
  generators_isBasis r

end Kourovka.«19.96»
