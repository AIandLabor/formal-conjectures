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
# Mathoverflow 153824

Is it possible to find four norms on the plane such that no three-dimensional normed space
contains four subspaces linearly isometric to these four normed planes?

*References:*
- [MathOverflow 153824](https://mathoverflow.net/questions/153824)
- Rolewicz, S., *Plane sections of centrally symmetric convex bodies*,
  Israel J. Math. 4 (1966), 135–138.
-/

@[expose] public section

namespace Mathoverflow153824

/--
A norm on the real plane, recorded by its norm function.
-/
structure PlaneNorm where
  /-- The norm function. -/
  n : (Fin 2 → ℝ) → ℝ
  /-- The function is nonnegative. -/
  nonneg : ∀ x, 0 ≤ n x
  /-- The norm vanishes only at zero. -/
  eq_zero : ∀ x, n x = 0 → x = 0
  /-- The norm is absolutely homogeneous. -/
  smul : ∀ (c : ℝ) x, n (c • x) = |c| * n x
  /-- The norm satisfies the triangle inequality. -/
  add_le : ∀ x y, n (x + y) ≤ n x + n y

/--
A norm on real $3$-space, recorded by its norm function.
-/
structure SpaceNorm where
  /-- The norm function. -/
  n : (Fin 3 → ℝ) → ℝ
  /-- The function is nonnegative. -/
  nonneg : ∀ x, 0 ≤ n x
  /-- The norm vanishes only at zero. -/
  eq_zero : ∀ x, n x = 0 → x = 0
  /-- The norm is absolutely homogeneous. -/
  smul : ∀ (c : ℝ) x, n (c • x) = |c| * n x
  /-- The norm satisfies the triangle inequality. -/
  add_le : ∀ x y, n (x + y) ≤ n x + n y

/--
The plane with norm `p` embeds linearly and isometrically into `3`-space with norm `q`.
-/
def Embeds (p : PlaneNorm) (q : SpaceNorm) : Prop :=
  ∃ f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ), ∀ x, q.n (f x) = p.n x

/--
Do there exist four norms on the plane such that no norm on `3`-space contains a linearly
isometric copy of each of them?
-/
@[category research open, question, AMS 46 52]
theorem mathoverflow_153824 :
    ∃ p : Fin 4 → PlaneNorm, ∀ q : SpaceNorm, ¬ ∀ i, Embeds (p i) q := by
  sorry

end Mathoverflow153824
