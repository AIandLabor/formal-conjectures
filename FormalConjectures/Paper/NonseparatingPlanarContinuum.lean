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
# Nonseparating planar continuum

Does any path-connected, compact set in the plane which does not separate the plane
have the fixed point property?

*Reference:* [Open Problem Garden](https://www.openproblemgarden.org/op/nonseparating_planar_continuum).
-/

@[expose] public section

namespace NonseparatingPlanarContinuum

/-- A set has the fixed point property if every continuous self-map has a fixed point. -/
def HasFixedPointProperty (X : Set (ℝ × ℝ)) : Prop :=
  ∀ f : X → X, Continuous f → ∃ x : X, f x = x

/--
**Nonseparating planar continuum.**

Does every path-connected compact subset of the plane whose complement is connected
have the fixed point property?
-/
@[category research open, question, AMS 54]
theorem nonseparating_planar_continuum :
    ∀ X : Set (ℝ × ℝ), X.Nonempty → IsPathConnected X → IsCompact X →
      IsConnected Xᶜ → HasFixedPointProperty X := by
  sorry

/-- The empty set is compact. -/
@[category test, AMS 54]
theorem empty_compact : IsCompact (∅ : Set (ℝ × ℝ)) :=
  isCompact_empty

/-- The plane is path-connected. -/
@[category test, AMS 54]
theorem plane_path_connected : IsPathConnected (Set.univ : Set (ℝ × ℝ)) :=
  isPathConnected_univ

/-- A singleton has the fixed point property. -/
@[category test, AMS 54]
theorem singleton_fixed_point (p : ℝ × ℝ) : HasFixedPointProperty {p} := by
  intro f hf
  refine ⟨⟨p, rfl⟩, ?_⟩
  apply Subtype.ext
  have h1 : (f ⟨p, rfl⟩).1 = p := (f ⟨p, rfl⟩).2
  exact h1

end NonseparatingPlanarContinuum
