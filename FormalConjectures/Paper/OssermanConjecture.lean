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
# The Osserman conjecture

A Riemannian manifold is Osserman when the eigenvalues of the Jacobi operator
$J_X(Y) = R(Y, X)X$ are independent of the unit tangent vector $X$. Osserman conjectured that
every such manifold is flat or locally isometric to a rank-one symmetric space.

Chi proved the conjecture in dimensions not divisible by $4$ and in dimension $4$. Nikolayevsky
proved it in every dimension other than $16$, and in dimension $16$ whenever no Jacobi eigenvalue
has multiplicity $7$ or $8$. The remaining $16$-dimensional case is the open content of the
conjecture. An October 2026 Hexagon preprint of Goel claims a proof of that remaining case; the
preprint is unrefereed, and the $16$-dimensional case is not treated here as settled.

*References:*
- [Os90] R. Osserman, *Curvature in the eighties*, Amer. Math. Monthly **97** (1990), 731–756.
- [Chi88] Q.-S. Chi, *A curvature characterization of certain locally rank-one symmetric spaces*,
  J. Differential Geom. **28** (1988), 187–202.
- [Ni05] Y. Nikolayevsky, *Osserman conjecture in dimension $n \ne 8, 16$*, Math. Ann. **331**
  (2005), 505–522.
- [Ni06] Y. Nikolayevsky, *On Osserman manifolds of dimension 16*, Contemporary Geometry and
  Related Topics, Univ. Belgrade, 2006, 379–398.
- [Go26] D. Goel, *The Osserman (1990) conjecture is fully resolved, and other miscellanea*,
  Hexagon preprint, 2026. https://hexagonmath.org/2611.00546v2
-/

@[expose] public section

namespace OssermanConjecture

open scoped RealInnerProductSpace

/-- The model tangent space of dimension `n`. -/
abbrev Tangent (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An algebraic curvature tensor, recorded through its values and Jacobi operators. -/
structure CurvatureData (n : ℕ) where
  /-- The curvature tensor `R(X, Y)Z`. -/
  R : Tangent n → Tangent n → Tangent n → Tangent n
  /-- The Jacobi operator `J_X(Y) = R(Y, X)X`. -/
  jacobi : Tangent n → Tangent n →ₗ[ℝ] Tangent n
  jacobi_eq : ∀ X Y, jacobi X Y = R Y X X

/-- The Jacobi characteristic polynomial is independent of the unit direction. -/
def IsOssermanTensor {n : ℕ} (C : CurvatureData n) : Prop :=
  ∀ X Y : Tangent n, ‖X‖ = 1 → ‖Y‖ = 1 → (C.jacobi X).charpoly = (C.jacobi Y).charpoly

/-- A curvature tensor is flat when it vanishes. -/
def IsFlatTensor {n : ℕ} (C : CurvatureData n) : Prop :=
  ∀ X Y Z, C.R X Y Z = 0

/-- The Jacobi operator of the constant-curvature tensor. -/
noncomputable def constantJacobi {n : ℕ} (κ : ℝ) (X : Tangent n) :
    Tangent n →ₗ[ℝ] Tangent n :=
  κ • (⟪X, X⟫ • (LinearMap.id : Tangent n →ₗ[ℝ] Tangent n) -
    (innerSL ℝ X).smulRight X)

/-- The constant-curvature tensor of sectional curvature `κ`. -/
noncomputable def constantCurvature (n : ℕ) (κ : ℝ) : CurvatureData n where
  R X Y Z := κ • (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y)
  jacobi := constantJacobi κ
  jacobi_eq X Y := by
    simp [constantJacobi, real_inner_comm]

/-- Riemannian data for an Osserman manifold: dimension, curvature at each point, and local
symmetry. -/
structure OssermanManifoldData where
  /-- The dimension. -/
  dim : ℕ
  /-- The underlying point set. -/
  Point : Type
  /-- The curvature tensor at each point, in an orthonormal frame. -/
  curvature : Point → CurvatureData dim
  /-- Local symmetry of the Levi-Civita connection. -/
  isLocallySymmetric : Prop

/-- A manifold is globally Osserman when every point has the same Jacobi characteristic
polynomial in every unit direction. -/
def IsGloballyOsserman (M : OssermanManifoldData) : Prop :=
  ∀ p q : M.Point, ∀ X Y : Tangent M.dim, ‖X‖ = 1 → ‖Y‖ = 1 →
    ((M.curvature p).jacobi X).charpoly = ((M.curvature q).jacobi Y).charpoly

/-- The manifold is flat. -/
def IsFlat (M : OssermanManifoldData) : Prop :=
  ∀ p, IsFlatTensor (M.curvature p)

/-- An orthogonal complex structure. -/
def IsComplexStructure {n : ℕ} (J : Tangent n →ₗ[ℝ] Tangent n) : Prop :=
  (∀ X, J (J X) = -X) ∧ ∀ X Y, ⟪J X, J Y⟫ = ⟪X, Y⟫

/-- The curvature tensor of a complex space form. -/
noncomputable def complexSpaceFormR {n : ℕ} (J : Tangent n →ₗ[ℝ] Tangent n) (c : ℝ)
    (X Y Z : Tangent n) : Tangent n :=
  c • (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y + ⟪J Y, Z⟫ • J X - ⟪J X, Z⟫ • J Y +
    (2 : ℝ) • ⟪X, J Y⟫ • J Z)

/-- The curvature tensor of a quaternionic space form. -/
noncomputable def quaternionicSpaceFormR {n : ℕ}
    (I J K : Tangent n →ₗ[ℝ] Tangent n) (c : ℝ) (X Y Z : Tangent n) : Tangent n :=
  complexSpaceFormR I c X Y Z + complexSpaceFormR J c X Y Z +
    complexSpaceFormR K c X Y Z - (2 * c) • (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y)

/-- Octonion multiplication, with the standard oriented triples. -/
def octonionMul (x y : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let p (i j : Fin 8) := x i * y j
  ![
    p 0 0 - p 1 1 - p 2 2 - p 3 3 - p 4 4 - p 5 5 - p 6 6 - p 7 7,
    p 0 1 + p 1 0 + p 2 4 + p 3 7 - p 4 2 + p 5 6 - p 6 5 - p 7 3,
    p 0 2 - p 1 4 + p 2 0 + p 3 5 + p 4 1 - p 5 3 + p 6 7 - p 7 6,
    p 0 3 - p 1 7 - p 2 5 + p 3 0 + p 4 6 + p 5 2 - p 6 4 + p 7 1,
    p 0 4 + p 1 2 - p 2 1 - p 3 6 + p 4 0 + p 5 7 + p 6 3 - p 7 5,
    p 0 5 - p 1 6 + p 2 3 - p 3 2 - p 4 7 + p 5 0 + p 6 1 + p 7 4,
    p 0 6 + p 1 5 - p 2 7 + p 3 4 - p 4 3 - p 5 1 + p 6 0 + p 7 2,
    p 0 7 + p 1 3 + p 2 6 - p 3 1 + p 4 5 - p 5 4 - p 6 2 + p 7 0
  ]

/-- Octonion conjugation. -/
def octonionConj (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![x 0, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, -x 7]

/-- Split a $16$-vector into a pair of octonions. -/
def asOctonionPair (X : Tangent 16) : (Fin 8 → ℝ) × (Fin 8 → ℝ) :=
  (fun i => X (Fin.castAdd 8 i), fun i => X (Fin.natAdd 8 i))

/-- Reassemble a pair of octonions into a $16$-vector. -/
def ofOctonionPair (x y : Fin 8 → ℝ) : Tangent 16 :=
  WithLp.toLp 2 fun i => if h : (i : ℕ) < 8 then x ⟨i, h⟩ else y ⟨i - 8, by omega⟩

/-- The auxiliary Brown--Gray tensor for the Cayley plane. -/
noncomputable def cayleyS (c : ℝ) (X Y Z : Tangent 16) : Tangent 16 :=
  let x := asOctonionPair X
  let y := asOctonionPair Y
  let z := asOctonionPair Z
  let left := (-c / 4) • fun i =>
    4 * (∑ j, y.1 j * z.1 j) * x.1 i +
      octonionMul (octonionMul z.1 y.2) (octonionConj x.2) i +
      octonionMul (octonionMul x.1 y.2) (octonionConj z.2) i
  let right := (-c / 4) • fun i =>
    4 * (∑ j, y.2 j * z.2 j) * x.2 i +
      octonionMul (octonionConj x.1) (octonionMul y.1 z.2) i +
      octonionMul (octonionConj z.1) (octonionMul y.1 x.2) i
  ofOctonionPair left right

/-- The curvature tensor of the Cayley projective plane, scaled by `c`. -/
noncomputable def cayleyCurvature (c : ℝ) (X Y Z : Tangent 16) : Tangent 16 :=
  cayleyS c X Y Z - cayleyS c Y X Z

/-- The curvature tensor agrees, at every point, with that of a rank-one symmetric space. -/
def HasRankOneSymmetricCurvature (M : OssermanManifoldData) : Prop :=
  (∃ κ : ℝ, ∀ p X Y Z,
      (M.curvature p).R X Y Z = κ • (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y)) ∨
    (∃ (J : Tangent M.dim →ₗ[ℝ] Tangent M.dim) (c : ℝ),
      IsComplexStructure J ∧ ∀ p X Y Z,
        (M.curvature p).R X Y Z = complexSpaceFormR J c X Y Z) ∨
    (∃ (I J K : Tangent M.dim →ₗ[ℝ] Tangent M.dim) (c : ℝ),
      IsComplexStructure I ∧ IsComplexStructure J ∧ IsComplexStructure K ∧
        (∀ X, I (J X) = K X) ∧ ∀ p X Y Z,
          (M.curvature p).R X Y Z = quaternionicSpaceFormR I J K c X Y Z) ∨
    (∃ hdim : M.dim = 16, ∃ c : ℝ, ∀ p (X Y Z : Tangent 16),
      (M.curvature p).R (hdim ▸ X) (hdim ▸ Y) (hdim ▸ Z) =
        hdim ▸ cayleyCurvature c X Y Z)

/-- The manifold is locally isometric to a rank-one symmetric space. -/
def IsLocallyRankOneSymmetric (M : OssermanManifoldData) : Prop :=
  M.isLocallySymmetric ∧ HasRankOneSymmetricCurvature M

/-- The zero curvature tensor is flat. -/
@[category test, AMS 53]
theorem isFlatTensor_zero (n : ℕ) :
    IsFlatTensor (n := n)
      { R := fun _ _ _ => 0
        jacobi := fun _ => 0
        jacobi_eq := by intros; simp } := by
  intro X Y Z
  rfl

/-- The Jacobi operator of a flat tensor vanishes. -/
@[category test, AMS 53]
theorem jacobi_eq_zero_of_flat {n : ℕ} {C : CurvatureData n} (hC : IsFlatTensor C)
    (X Y : Tangent n) : C.jacobi X Y = 0 := by
  rw [C.jacobi_eq, hC]

/-- Every flat curvature tensor is Osserman. -/
@[category test, AMS 53]
theorem isOssermanTensor_of_flat {n : ℕ} {C : CurvatureData n} (hC : IsFlatTensor C) :
    IsOssermanTensor C := by
  intro X Y _ _
  have hX : C.jacobi X = 0 :=
    LinearMap.ext fun Z => jacobi_eq_zero_of_flat hC X Z
  have hY : C.jacobi Y = 0 :=
    LinearMap.ext fun Z => jacobi_eq_zero_of_flat hC Y Z
  rw [hX, hY]

/-- For a unit vector, the constant-curvature Jacobi operator fixes the orthogonal complement
with eigenvalue `κ` and sends the vector itself to zero. -/
@[category test, AMS 53]
theorem constantJacobi_unit {n : ℕ} (κ : ℝ) {X Y : Tangent n} (hX : ‖X‖ = 1) :
    constantJacobi κ X X = 0 ∧
      (⟪Y, X⟫ = 0 → constantJacobi κ X Y = κ • Y) := by
  constructor
  · simp [constantJacobi, hX]
  · intro hY
    have hYX : ⟪X, Y⟫ = 0 := by rw [real_inner_comm, hY]
    simp [constantJacobi, hX, hYX]

/-- Constant-curvature tensors are Osserman: the Jacobi characteristic polynomial does not
depend on the unit direction. -/
@[category test, AMS 53]
theorem constantCurvature_isOsserman (n : ℕ) (κ : ℝ) :
    IsOssermanTensor (constantCurvature n κ) := by
  intro X Y hX hY
  by_cases hXY : X = Y
  · simp [hXY]
  · let u := X - Y
    have hu : u ≠ 0 := sub_ne_zero.mpr hXY
    let e := (ℝ ∙ u)ᗮ.reflection
    have href : (ℝ ∙ u).reflection X = -Y := by
      rw [Submodule.reflection_singleton_apply]
      have hu2 : ‖u‖ ^ 2 = 2 - 2 * ⟪X, Y⟫ := by
        simp [u, norm_sub_sq_real, hX, hY]
        ring
      have hinner : ⟪u, X⟫ = 1 - ⟪X, Y⟫ := by
        simp [u, inner_sub_left, inner_self_eq_norm_sq_to_K, hX, real_inner_comm]
      have hne : (1 - ⟪X, Y⟫) ≠ 0 := by
        intro h0
        have hinner1 : ⟪X, Y⟫ = 1 := by linarith
        have hsq : ‖X - Y‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hX, hY, hinner1]
          ring
        exact hXY (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
      have hcoeff : 2 * (⟪u, X⟫ / ‖u‖ ^ 2) = 1 := by
        rw [hu2, hinner]
        field_simp [hne]
      have hsmul : (2 : ℕ) • ((⟪u, X⟫ / ↑‖u‖ ^ 2) • u) = u := by
        rw [← Nat.cast_smul_eq_nsmul ℝ (2 : ℕ), smul_smul]
        norm_num
        rw [hcoeff, one_smul]
      calc
        (2 : ℕ) • ((⟪u, X⟫ / ↑‖u‖ ^ 2) • u) - X = u - X := by rw [hsmul]
        _ = -Y := by simp [u]
    have he : e X = Y := by
      have hrefl : e X = - (ℝ ∙ u).reflection X := by
        simp [e, Submodule.reflection_orthogonal_apply]
      rw [hrefl, href, neg_neg]
    have hconj : (constantCurvature n κ).jacobi Y =
        e.toLinearEquiv.conj ((constantCurvature n κ).jacobi X) := by
      apply LinearMap.ext
      intro Z
      have hpres : ∀ A B : Tangent n, ⟪e A, e B⟫ = ⟪A, B⟫ := fun A B => e.inner_map_map A B
      have hsymm : e (e.symm Z) = Z := e.apply_symm_apply Z
      change constantJacobi κ Y Z = e (constantJacobi κ X (e.symm Z))
      have hleft : constantJacobi κ Y Z = κ • (Z - ⟪Y, Z⟫ • Y) := by
        simp [constantJacobi, hY]
      have hright : constantJacobi κ X (e.symm Z) = κ • (e.symm Z - ⟪X, e.symm Z⟫ • X) := by
        simp [constantJacobi, hX]
      rw [hleft, hright, map_smul, map_sub, map_smul, hsymm, ← he]
      have hinner : ⟪e X, Z⟫ = ⟪X, e.symm Z⟫ := by
        conv_lhs => rw [← hsymm]
        exact hpres X (e.symm Z)
      rw [hinner]
    rw [hconj]
    exact (LinearEquiv.charpoly_conj e.toLinearEquiv _).symm

/--
The Osserman conjecture in dimension $16$. Every globally Osserman Riemannian manifold of
dimension $16$ is flat or locally isometric to a rank-one symmetric space.
-/
@[category research open, AMS 53]
theorem osserman_conjecture_dim_sixteen (M : OssermanManifoldData)
    (_hdim : M.dim = 16) (_hOss : IsGloballyOsserman M) :
    IsFlat M ∨ IsLocallyRankOneSymmetric M := by
  sorry

end OssermanConjecture
