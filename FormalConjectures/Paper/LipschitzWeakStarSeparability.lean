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
# Weak* Separability of the Space of Lipschitz Functions

*Reference:* Leandro Candido, Marek Cúth, and Benjamin Vejnar,
*On the weak* separability of the space of Lipschitz functions*,
arXiv:2406.03982 (2024), Conjecture A.

Given a pointed metric space $(M, d, x_0)$, let $\operatorname{Lip}_0(M)$ denote the Banach space
of real-valued Lipschitz functions on $M$ vanishing at $x_0$, equipped with the Lipschitz norm
$\|f\|_{\operatorname{Lip}} = \inf\{C \ge 0 : \forall x, y \in M,\ |f(x) - f(y)| \le C\, d(x, y)\}$.
Its canonical predual is the *Lipschitz-free space*
$\mathcal{F}(M) = \overline{\operatorname{span}}\{\delta(x) : x \in M\} \subseteq \operatorname{Lip}_0(M)^*$,
where $\delta(x)(f) = f(x)$, so that $\operatorname{Lip}_0(M) \cong \mathcal{F}(M)^*$ carries
a canonical weak* topology.

Candido, Cúth, and Vejnar (2024) conjectured that whenever $M$ has density at most the continuum
$\mathfrak{c} = 2^{\aleph_0}$, the weak* space $(\operatorname{Lip}_0(M), w^*)$ is separable.
-/

@[expose] public section

namespace LipschitzWeakStarSeparability

/-- Real-valued Lipschitz functions on a pointed metric space $(M, x_0)$ vanishing at $x_0$. -/
@[ext]
structure Lip0 (M : Type*) [MetricSpace M] (x₀ : M) where
  toFun : M → ℝ
  map_base : toFun x₀ = 0
  exists_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, |toFun x - toFun y| ≤ C * dist x y

namespace Lip0

variable {M : Type*} [MetricSpace M] {x₀ : M}

instance : Zero (Lip0 M x₀) :=
  ⟨⟨fun _ => 0, rfl, ⟨0, le_rfl, fun x y => by simp⟩⟩⟩

instance : Add (Lip0 M x₀) :=
  ⟨fun f g => ⟨fun x => f.toFun x + g.toFun x, by simp [f.map_base, g.map_base], by
    rcases f.exists_lip with ⟨Cf, hCf, hf⟩
    rcases g.exists_lip with ⟨Cg, hCg, hg⟩
    refine ⟨Cf + Cg, add_nonneg hCf hCg, fun x y => ?_⟩
    calc |(f.toFun x + g.toFun x) - (f.toFun y + g.toFun y)|
        = |(f.toFun x - f.toFun y) + (g.toFun x - g.toFun y)| := by ring_nf
      _ ≤ |f.toFun x - f.toFun y| + |g.toFun x - g.toFun y| := abs_add_le _ _
      _ ≤ Cf * dist x y + Cg * dist x y := add_le_add (hf x y) (hg x y)
      _ = (Cf + Cg) * dist x y := by ring⟩⟩

instance : Neg (Lip0 M x₀) :=
  ⟨fun f => ⟨fun x => -f.toFun x, by simp [f.map_base], by
    rcases f.exists_lip with ⟨C, hC, hf⟩
    refine ⟨C, hC, fun x y => ?_⟩
    have h : |-f.toFun x - -f.toFun y| = |f.toFun x - f.toFun y| := by
      rw [show -f.toFun x - -f.toFun y = -(f.toFun x - f.toFun y) by ring, abs_neg]
    rw [h]
    exact hf x y⟩⟩

instance : Sub (Lip0 M x₀) :=
  ⟨fun f g => f + -g⟩

instance : SMul ℝ (Lip0 M x₀) :=
  ⟨fun c f => ⟨fun x => c * f.toFun x, by simp [f.map_base], by
    rcases f.exists_lip with ⟨C, hC, hf⟩
    refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun x y => ?_⟩
    calc |c * f.toFun x - c * f.toFun y|
        = |c| * |f.toFun x - f.toFun y| := by rw [← mul_sub, abs_mul]
      _ ≤ |c| * (C * dist x y) := mul_le_mul_of_nonneg_left (hf x y) (abs_nonneg c)
      _ = (|c| * C) * dist x y := by ring⟩⟩

instance : AddCommGroup (Lip0 M x₀) where
  add_assoc a b c := by ext x; exact add_assoc (a.toFun x) (b.toFun x) (c.toFun x)
  zero_add a := by ext x; exact zero_add (a.toFun x)
  add_zero a := by ext x; exact add_zero (a.toFun x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel (a.toFun x)
  add_comm a b := by ext x; exact add_comm (a.toFun x) (b.toFun x)

instance : Module ℝ (Lip0 M x₀) where
  one_smul a := by ext x; exact one_mul (a.toFun x)
  mul_smul c d a := by ext x; exact mul_assoc c d (a.toFun x)
  smul_zero c := by ext x; exact mul_zero c
  smul_add c a b := by ext x; exact mul_add c (a.toFun x) (b.toFun x)
  add_smul c d a := by ext x; exact add_mul c d (a.toFun x)
  zero_smul a := by ext x; exact zero_mul (a.toFun x)

/-- The Lipschitz norm $\|f\|_{\operatorname{Lip}} = \inf\{C \ge 0 : \forall x, y,\
|f(x) - f(y)| \le C\, d(x, y)\}$. -/
noncomputable def lipNorm (f : Lip0 M x₀) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x y : M, |f.toFun x - f.toFun y| ≤ C * dist x y}

noncomputable instance : Norm (Lip0 M x₀) := ⟨lipNorm⟩

/-- Core normed space axioms for $\operatorname{Lip}_0(M)$. -/
@[category API, AMS 46]
theorem normedSpaceCore : NormedSpace.Core ℝ (Lip0 M x₀) where
  norm_nonneg f := Real.sInf_nonneg fun _ hC => hC.1
  norm_eq_zero_iff f := by
    have hlip : ∀ x y : M, |f.toFun x - f.toFun y| ≤ ‖f‖ * dist x y := fun x y => by
      by_cases hxy : dist x y = 0
      · rw [dist_eq_zero.mp hxy, sub_self, abs_zero, dist_self, mul_zero]
      · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
        rw [← div_le_iff₀ hpos]
        exact le_csInf f.exists_lip fun C hC => (div_le_iff₀ hpos).mpr (hC.2 x y)
    constructor
    · intro h0
      ext x
      have h := hlip x x₀
      rw [h0, zero_mul, f.map_base, sub_zero] at h
      exact abs_nonpos_iff.mp h
    · rintro rfl
      refine le_antisymm ?_ (Real.sInf_nonneg fun _ hC => hC.1)
      exact csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨le_rfl, fun x y => by
        show |(0 : ℝ) - 0| ≤ 0 * dist x y; simp⟩
  norm_smul c f := by
    have hlip : ∀ (g : Lip0 M x₀) (x y : M), |g.toFun x - g.toFun y| ≤ ‖g‖ * dist x y :=
      fun g x y => by
        by_cases hxy : dist x y = 0
        · rw [dist_eq_zero.mp hxy, sub_self, abs_zero, dist_self, mul_zero]
        · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
          rw [← div_le_iff₀ hpos]
          exact le_csInf g.exists_lip fun C hC => (div_le_iff₀ hpos).mpr (hC.2 x y)
    have hnn : ∀ g : Lip0 M x₀, 0 ≤ ‖g‖ := fun g => Real.sInf_nonneg fun _ hC => hC.1
    have hle : ‖c • f‖ ≤ |c| * ‖f‖ :=
      csInf_le ⟨0, fun _ hx => hx.1⟩
        ⟨mul_nonneg (abs_nonneg c) (hnn f), fun x y => by
          calc |c * f.toFun x - c * f.toFun y|
              = |c| * |f.toFun x - f.toFun y| := by rw [← mul_sub, abs_mul]
            _ ≤ |c| * (‖f‖ * dist x y) := mul_le_mul_of_nonneg_left (hlip f x y) (abs_nonneg c)
            _ = (|c| * ‖f‖) * dist x y := by ring⟩
    by_cases hc : c = 0
    · subst hc
      have h0 : (0 : ℝ) • f = 0 := zero_smul ℝ f
      rw [h0, Real.norm_eq_abs, abs_zero, zero_mul]
      refine le_antisymm ?_ (hnn 0)
      exact csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨le_rfl, fun x y => by
        show |(0 : ℝ) - 0| ≤ 0 * dist x y; simp⟩
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      have hge : |c| * ‖f‖ ≤ ‖c • f‖ := by
        rw [← le_div_iff₀' hcpos]
        refine csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨div_nonneg (hnn (c • f)) hcpos.le, fun x y => ?_⟩
        have h := hlip (c • f) x y
        have heq : |c * f.toFun x - c * f.toFun y| = |c| * |f.toFun x - f.toFun y| := by
          rw [← mul_sub, abs_mul]
        rw [show (c • f).toFun x = c * f.toFun x from rfl,
            show (c • f).toFun y = c * f.toFun y from rfl, heq] at h
        calc |f.toFun x - f.toFun y|
            = (|c| * |f.toFun x - f.toFun y|) / |c| := by field_simp
          _ ≤ (‖c • f‖ * dist x y) / |c| := div_le_div_of_nonneg_right h hcpos.le
          _ = ‖c • f‖ / |c| * dist x y := by ring
      rw [Real.norm_eq_abs]
      exact le_antisymm hle hge
  norm_triangle f g := by
    have hlip : ∀ (u : Lip0 M x₀) (x y : M), |u.toFun x - u.toFun y| ≤ ‖u‖ * dist x y :=
      fun u x y => by
        by_cases hxy : dist x y = 0
        · rw [dist_eq_zero.mp hxy, sub_self, abs_zero, dist_self, mul_zero]
        · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
          rw [← div_le_iff₀ hpos]
          exact le_csInf u.exists_lip fun C hC => (div_le_iff₀ hpos).mpr (hC.2 x y)
    have hnn : ∀ u : Lip0 M x₀, 0 ≤ ‖u‖ := fun u => Real.sInf_nonneg fun _ hC => hC.1
    exact csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨add_nonneg (hnn f) (hnn g), fun x y => by
      calc |(f.toFun x + g.toFun x) - (f.toFun y + g.toFun y)|
          = |(f.toFun x - f.toFun y) + (g.toFun x - g.toFun y)| := by ring_nf
        _ ≤ |f.toFun x - f.toFun y| + |g.toFun x - g.toFun y| := abs_add_le _ _
        _ ≤ ‖f‖ * dist x y + ‖g‖ * dist x y := add_le_add (hlip f x y) (hlip g x y)
        _ = (‖f‖ + ‖g‖) * dist x y := by ring⟩

noncomputable instance : NormedAddCommGroup (Lip0 M x₀) :=
  NormedAddCommGroup.ofCore normedSpaceCore

noncomputable instance : NormedSpace ℝ (Lip0 M x₀) :=
  NormedSpace.ofCore normedSpaceCore

/-- Point evaluation $\delta(x) : \operatorname{Lip}_0(M) \to \mathbb{R}$, $f \mapsto f(x)$,
as a bounded linear functional on $\operatorname{Lip}_0(M)$. -/
noncomputable def delta (x : M) : StrongDual ℝ (Lip0 M x₀) :=
  LinearMap.mkContinuous
    ({ toFun := fun (f : Lip0 M x₀) => f.toFun x
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Lip0 M x₀ →ₗ[ℝ] ℝ)
    (dist x x₀)
    fun f => by
      have h : |f.toFun x - f.toFun x₀| ≤ ‖f‖ * dist x x₀ := by
        by_cases hxy : dist x x₀ = 0
        · rw [dist_eq_zero.mp hxy, sub_self, abs_zero, dist_self, mul_zero]
        · have hpos : 0 < dist x x₀ := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
          rw [← div_le_iff₀ hpos]
          exact le_csInf f.exists_lip fun C hC => (div_le_iff₀ hpos).mpr (hC.2 x x₀)
      rw [f.map_base, sub_zero] at h
      simpa [Real.norm_eq_abs, mul_comm] using h

end Lip0

/-- The *Lipschitz-free space* $\mathcal{F}(M)$ over a pointed metric space $(M, x_0)$, defined
as the closed linear span of the evaluation functionals $\{\delta(x) : x \in M\}$ inside
$\operatorname{Lip}_0(M)^*$. Its weak* dual `WeakDual ℝ (LipFreeSpace M x₀)` is
$(\operatorname{Lip}_0(M), w^*)$. -/
noncomputable def LipFreeSpace (M : Type*) [MetricSpace M] (x₀ : M) :
    Submodule ℝ (StrongDual ℝ (Lip0 M x₀)) :=
  (Submodule.span ℝ (Set.range (Lip0.delta (M := M) (x₀ := x₀)))).topologicalClosure

/--
**Candido–Cúth–Vejnar Conjecture A** (arXiv:2406.03982).
If $(M, x_0)$ is a pointed metric space with a dense subset of cardinality at most the continuum
$\mathfrak{c} = 2^{\aleph_0}$, then the space of Lipschitz functions $(\operatorname{Lip}_0(M), w^*)
\cong (\mathcal{F}(M)^*, w^*)$ is separable.
-/
@[category research open, AMS 46]
theorem lipschitz_weak_star_separability
    (M : Type) [MetricSpace M] (x₀ : M)
    (hdens : ∃ D : Set M, Dense D ∧ Cardinal.mk D ≤ Cardinal.continuum) :
    TopologicalSpace.SeparableSpace (WeakDual ℝ (LipFreeSpace M x₀)) := by
  sorry

end LipschitzWeakStarSeparability
