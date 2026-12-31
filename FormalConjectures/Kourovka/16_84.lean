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
# Kourovka Problem 16.84

Can the braid group $B_n$, for $n \geqslant 4$, act faithfully on a regular rooted tree by
finite-state automorphisms? Such an action is known for $B_3$.

The vertices of the regular rooted $d$-ary tree are finite words over an alphabet of size $d$.
An automorphism is a bijection of words that preserves length and prefixes. It is finite-state
when it has only finitely many distinct sections.

*References:*
* V. I. Sushchanskiĭ, The Kourovka Notebook, Problem 16.84.
-/

@[expose] public section

namespace Kourovka.«16.84»

/-- The relators of the braid group $B_n$ on the generators $\sigma_0,\dots,\sigma_{n-2}$. -/
def braidRelators (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | ∃ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∧
      r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹} ∪
    {r | ∃ i j : Fin (n - 1), (i : ℕ) + 1 = j ∧
      r = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹}

/-- The braid group $B_n$ on $n$ strands. -/
abbrev BraidGroup (n : ℕ) : Type := PresentedGroup (braidRelators n)

/-- A word on a (d)-letter alphabet, a vertex of the regular rooted tree. -/
abbrev Word (d : ℕ) := List (Fin d)

/-- A tree automorphism: a bijection of words preserving length and prefixes. -/
def IsTreeAut (d : ℕ) (f : Word d → Word d) : Prop :=
  Function.Bijective f ∧
    (∀ w, (f w).length = w.length) ∧
    ∀ u v, u <+: v → f u <+: f v

/-- The section of (f) at the vertex (u), read on the subtree below (u). -/
def IsSection (d : ℕ) (f : Word d → Word d) (u : Word d) (g : Word d → Word d) : Prop :=
  ∀ v, f (u ++ v) = f u ++ g v

/-- An automorphism is finite-state when only finitely many maps arise as its sections. -/
def IsFiniteState (d : ℕ) (f : Word d → Word d) : Prop :=
  IsTreeAut d f ∧
    {g : Word d → Word d | ∃ u : Word d, IsSection d f u g}.Finite

/-- The braid group acts faithfully by finite-state automorphisms of some regular rooted tree. -/
def HasFaithfulFiniteStateAction (n : ℕ) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧
    ∃ φ : BraidGroup n → (Word d → Word d),
      Function.Injective φ ∧
        (∀ g, IsFiniteState d (φ g)) ∧
        φ 1 = id ∧
        ∀ g h, φ (g * h) = φ g ∘ φ h

/-- The identity is a tree automorphism. -/
@[category test, AMS 20]
theorem id_isTreeAut (d : ℕ) : IsTreeAut d (id : Word d → Word d) := by
  refine ⟨Function.bijective_id, fun _ => rfl, ?_⟩
  intro u v h
  exact h

/-- The identity is a section of itself at every vertex. -/
@[category test, AMS 20]
theorem id_isSection (d : ℕ) (u : Word d) : IsSection d id u id := by
  intro v
  rfl

/-- The identity is finite-state. -/
@[category test, AMS 20]
theorem id_isFiniteState (d : ℕ) : IsFiniteState d (id : Word d → Word d) := by
  refine ⟨id_isTreeAut d, ?_⟩
  have hset : {g : Word d → Word d | ∃ u : Word d, IsSection d id u g} = {id} := by
    ext g
    constructor
    · rintro ⟨u, hu⟩
      have : g = id := by
        funext v
        have h := hu v
        -- h : u ++ v = u ++ g v
        exact (List.append_cancel_left h).symm
      simp [this]
    · intro hg
      simp at hg
      subst hg
      exact ⟨[], id_isSection d []⟩
  rw [hset]
  exact Set.finite_singleton id

/-- The braid relation holds in (B_n). -/
@[category test, AMS 20]
theorem braid_relation {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    (PresentedGroup.of i * PresentedGroup.of j * PresentedGroup.of i : BraidGroup n) =
      PresentedGroup.of j * PresentedGroup.of i * PresentedGroup.of j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr ⟨i, j, h, rfl⟩)

/--
**Kourovka 16.84.**

Can the braid group (B_n), for (n \geqslant 4), act faithfully on a regular rooted tree
by finite-state automorphisms?
-/
@[category research open, question, AMS 20]
theorem kourovka_16_84 :
    ∀ n : ℕ, 4 ≤ n → HasFaithfulFiniteStateAction n := by
  sorry

end Kourovka.«16.84»
