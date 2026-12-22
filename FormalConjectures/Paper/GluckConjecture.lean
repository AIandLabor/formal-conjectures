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
# Gluck's conjecture

*References:*
* D. Gluck, *The largest irreducible character degree of a finite group*,
  Canad. J. Math. **37** (1985), 442–451.
* G. Qian and Y. Yang, *The largest character degree, conjugacy class size and subgroups of
  finite groups*, Comm. Algebra **46** (2018), 2218–2226.
* B. Zhang, *A Proof of Gluck's Conjecture*, [arXiv:2608.11525](https://arxiv.org/abs/2608.11525)
  (2026).

Let $G$ be a finite group, let $F(G)$ be its Fitting subgroup, and let $b(G)$ be the largest
degree of an irreducible complex character of $G$. Gluck proved that if $G$ is solvable then
$|G:F(G)|\le b(G)^{13/2}$, and recorded that no solvable example with $|G:F(G)|>b(G)^2$ was
known. The bound $|G:F(G)|\le b(G)^2$ for finite solvable groups is **Gluck's conjecture**.
Qian and Yang proved that if $H$ is a solvable $\pi$-subgroup of a finite group $G$, then
$|H\mathbf{O}_\pi(G)/\mathbf{O}_\pi(G)|\le b(G)^3$. A 2026 preprint of Zhang claims a proof of
the square bound; the statement is recorded here in its classical form.
-/

@[expose] public section

open CategoryTheory Module

namespace GluckConjecture

/-- The Fitting subgroup $F(G)$: the join of all normal nilpotent subgroups of $G$. -/
def fittingSubgroup (G : Type*) [Group G] : Subgroup G :=
  ⨆ (N : Subgroup G) (_ : N.Normal) (_ : Group.IsNilpotent N), N

/-- `d` is an irreducible complex character degree of `G` if it is the dimension of a simple
finite-dimensional complex representation of `G`. -/
def IsIrrCharDegree (G : Type*) [Group G] (d : ℕ) : Prop :=
  ∃ V : FDRep ℂ G, Simple V ∧ finrank ℂ V = d

/-- The largest irreducible complex character degree $b(G)$. -/
noncomputable def maxCharDegree (G : Type*) [Group G] : ℕ :=
  sSup {d : ℕ | IsIrrCharDegree G d}

@[category API, AMS 20]
lemma maxCharDegree_eq_maxCharacterDegree (G : Type*) [Group G] :
    maxCharDegree G = Group.maxCharacterDegree G :=
  rfl

/-- The inclusion of a subrepresentation, as a morphism of finite-dimensional representations. -/
noncomputable def incl {G : Type*} [Group G] {V : FDRep ℂ G} (W : Subrepresentation V.ρ) :
    FDRep.of W.toRepresentation ⟶ V where
  hom := FGModuleCat.ofHom W.toSubmodule.subtype
  comm := by
    intro g
    ext x
    rfl

@[category API, AMS 20]
lemma isZero_iff_subsingleton {G : Type*} [Group G] (V : FDRep ℂ G) :
    Limits.IsZero V ↔ Subsingleton V := by
  constructor
  · intro h
    have hid : (𝟙 V : V ⟶ V) = 0 := h.eq_of_src _ _
    refine ⟨fun x y => ?_⟩
    have hx : x = 0 := by
      have h1 : (ConcreteCategory.hom (𝟙 V : V ⟶ V)) x = x := rfl
      have h2 : (ConcreteCategory.hom (0 : V ⟶ V)) x = 0 := rfl
      rw [hid] at h1
      exact h1.symm.trans h2
    have hy : y = 0 := by
      have h1 : (ConcreteCategory.hom (𝟙 V : V ⟶ V)) y = y := rfl
      have h2 : (ConcreteCategory.hom (0 : V ⟶ V)) y = 0 := rfl
      rw [hid] at h1
      exact h1.symm.trans h2
    simp [hx, hy]
  · intro h
    rw [Limits.IsZero.iff_id_eq_zero]
    ext x
    exact Subsingleton.elim _ _

@[category API, AMS 20]
lemma simple_trivial {G : Type*} [Group G] :
    Simple (FDRep.of (Representation.trivial ℂ G ℂ)) := by
  let V := FDRep.of (Representation.trivial ℂ G ℂ)
  let F1 := forget₂ (FDRep ℂ G) (Rep ℂ G)
  let F2 := Rep.toModuleMonoidAlgebra (k := ℂ) (G := G)
  have hmod : Simple (ModuleCat.of (MonoidAlgebra ℂ G) (Representation.trivial ℂ G ℂ).asModule) := by
    have h : finrank ℂ (Representation.trivial ℂ G ℂ).asModule = 1 := by
      change finrank ℂ ℂ = 1
      exact finrank_self ℂ
    exact simple_iff_isSimpleModule.mpr
      ((isSimpleModule_iff _ _).mpr
        (is_simple_module_of_finrank_eq_one (K := ℂ) (A := MonoidAlgebra ℂ G) h))
  have hF : Simple (F2.obj (F1.obj V)) := by
    change Simple (ModuleCat.of (MonoidAlgebra ℂ G) (Representation.trivial ℂ G ℂ).asModule)
    exact hmod
  have : Simple (F1.obj V) := Functor.simple_of_simple_obj F2 (F1.obj V)
  exact Functor.simple_of_simple_obj F1 V

@[category API, AMS 20]
lemma isIrreducible_of_simple {G : Type*} [Group G] (V : FDRep ℂ G) [Simple V] :
    Representation.IsIrreducible V.ρ := by
  change IsSimpleOrder (Subrepresentation V.ρ)
  have hntV : Nontrivial V := by
    have := Simple.not_isZero V
    rw [isZero_iff_subsingleton] at this
    exact not_subsingleton_iff_nontrivial.mp this
  have : Nontrivial (Subrepresentation V.ρ) := by
    refine ⟨⊥, ⊤, ?_⟩
    intro h
    have : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top this
  refine ⟨fun W => ?_⟩
  by_cases h0 : incl W = 0
  · left
    apply Subrepresentation.toSubmodule_injective
    rw [show (⊥ : Subrepresentation V.ρ).toSubmodule = ⊥ from rfl, Submodule.eq_bot_iff]
    intro x hx
    have h1 : (ConcreteCategory.hom (incl W)) ⟨x, hx⟩ = x := rfl
    have h2 : (ConcreteCategory.hom (0 : FDRep.of W.toRepresentation ⟶ V)) ⟨x, hx⟩ = 0 := rfl
    rw [h0] at h1
    exact h1.symm.trans h2
  · right
    have : Mono (incl W) := ConcreteCategory.mono_of_injective _ W.toSubmodule.injective_subtype
    have : IsIso (incl W) := (Simple.mono_isIso_iff_nonzero (incl W)).2 h0
    apply Subrepresentation.toSubmodule_injective
    rw [show (⊤ : Subrepresentation V.ρ).toSubmodule = ⊤ from rfl, Submodule.eq_top_iff']
    intro v
    have hsurj : Function.Surjective (ConcreteCategory.hom (incl W)) :=
      (ConcreteCategory.bijective_of_isIso (incl W)).2
    obtain ⟨w, hw⟩ := hsurj v
    have : (w : V) = v := hw
    exact this ▸ w.property

@[category API, AMS 20]
lemma isSimpleModule_of_simple {G : Type*} [Group G] (V : FDRep ℂ G) [Simple V] :
    IsSimpleModule (MonoidAlgebra ℂ G) (Representation.asModule V.ρ) :=
  (Representation.irreducible_iff_isSimpleModule_asModule V.ρ).mp (isIrreducible_of_simple V)

@[category API, AMS 20]
lemma nontrivial_asModule_of_simple {G : Type*} [Group G] (V : FDRep ℂ G) [Simple V] :
    Nontrivial (Representation.asModule V.ρ) := by
  have : Nontrivial V := by
    have := Simple.not_isZero V
    rw [isZero_iff_subsingleton] at this
    exact not_subsingleton_iff_nontrivial.mp this
  exact inferInstanceAs (Nontrivial V)

@[category API, AMS 20]
lemma finrank_le_card_of_simple {G : Type*} [Group G] [Finite G] (V : FDRep ℂ G) [Simple V] :
    finrank ℂ V ≤ Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let ρ : Representation ℂ G V := V.ρ
  have : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule := isSimpleModule_of_simple V
  have : Nontrivial ρ.asModule := nontrivial_asModule_of_simple V
  obtain ⟨m, hm⟩ := exists_ne (0 : ρ.asModule)
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton (MonoidAlgebra ℂ G) ρ.asModule m) :=
    IsSimpleModule.toSpanSingleton_surjective _ hm
  let f : MonoidAlgebra ℂ G →ₗ[ℂ] ρ.asModule :=
    (LinearMap.toSpanSingleton (MonoidAlgebra ℂ G) ρ.asModule m).restrictScalars ℂ
  have hf : Function.Surjective f := hsurj
  have hle := LinearMap.finrank_le_finrank_of_surjective (R := ℂ) hf
  have hfin : finrank ℂ (MonoidAlgebra ℂ G) = Nat.card G := by
    rw [finrank_eq_card_basis (MonoidAlgebra.basis G ℂ), Fintype.card_eq_nat_card]
  have hV : finrank ℂ ρ.asModule = finrank ℂ V := ρ.asModuleEquiv.finrank_eq
  calc
    finrank ℂ V = finrank ℂ ρ.asModule := hV.symm
    _ ≤ finrank ℂ (MonoidAlgebra ℂ G) := hle
    _ = Nat.card G := hfin

@[category API, AMS 20]
lemma bddAbove_irrCharDegree {G : Type*} [Group G] [Finite G] :
    BddAbove {d : ℕ | IsIrrCharDegree G d} := by
  refine ⟨Nat.card G, ?_⟩
  intro d hd
  obtain ⟨V, hV, rfl⟩ := hd
  have : Simple V := hV
  exact finrank_le_card_of_simple V

/-- If $G$ is nilpotent, then $F(G)=G$. -/
@[category API, AMS 20]
theorem fittingSubgroup_eq_top_of_isNilpotent {G : Type*} [Group G] [Group.IsNilpotent G] :
    fittingSubgroup G = ⊤ := by
  refine top_le_iff.mp ?_
  refine le_iSup_of_le (⊤ : Subgroup G) ?_
  refine le_iSup_of_le (inferInstance : (⊤ : Subgroup G).Normal) ?_
  refine le_iSup_of_le ((Group.isNilpotent_top).2 inferInstance) ?_
  exact le_rfl

/-- The trivial representation is irreducible of degree $1$, so $1$ is always an irreducible
complex character degree. -/
@[category test, AMS 20]
theorem one_mem_irrCharDegrees (G : Type*) [Group G] : IsIrrCharDegree G 1 := by
  refine ⟨FDRep.of (Representation.trivial ℂ G ℂ), simple_trivial, ?_⟩
  change finrank ℂ ℂ = 1
  exact finrank_self ℂ

/-- Every finite group has largest irreducible character degree at least $1$. -/
@[category API, AMS 20]
theorem one_le_maxCharDegree (G : Type*) [Group G] [Finite G] : 1 ≤ maxCharDegree G :=
  le_csSup bddAbove_irrCharDegree (one_mem_irrCharDegrees G)

/-- **Gluck's conjecture.** If $G$ is a finite solvable group, then $|G:F(G)|\le b(G)^2$. -/
@[category research open, AMS 20]
theorem gluck_conjecture (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] :
    (fittingSubgroup G).index ≤ maxCharDegree G ^ 2 := by
  sorry

/-- Gluck's conjecture holds for finite nilpotent groups: $F(G)=G$, so the index is $1$. -/
@[category test, AMS 20]
theorem gluck_conjecture_of_isNilpotent (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] :
    (fittingSubgroup G).index ≤ maxCharDegree G ^ 2 := by
  rw [fittingSubgroup_eq_top_of_isNilpotent, Subgroup.index_top]
  exact Nat.one_le_pow 2 _ (one_le_maxCharDegree G)

/-- Gluck's conjecture holds for finite abelian groups, which are nilpotent. -/
@[category test, AMS 20]
theorem gluck_conjecture_of_commGroup (G : Type*) [CommGroup G] [Finite G] :
    (fittingSubgroup G).index ≤ maxCharDegree G ^ 2 :=
  gluck_conjecture_of_isNilpotent G

end GluckConjecture
