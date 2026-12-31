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
# Monochromatic reachability in arc-coloured digraphs

For every number of colours `k`, is there an integer `f(k)` such that every finite digraph whose
arcs are coloured with `k` colours has a set `S` of vertices, equal to a union of `f(k)` stable
sets, such that every vertex has a monochromatic directed path to some vertex of `S`?

A stable set is a set of vertices with no arc between two distinct members in either direction.
The tournament case, and more generally the case of bounded stability number, was proved by
Bousquet, Lochet and Thomassé.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/monochromatoc_reachability_in_arc_colored_digraphs)
* [SSW82] Sands, B., Sauer, N., Woodrow, R. (1982). *On monochromatic paths in edge-coloured
  digraphs*. J. Combin. Theory Ser. B 33, 271–275.
-/

@[expose] public section

namespace MonochromaticReachabilityDigraphs

variable {V : Type*}

/-- `w` is reachable from `v` by a monochromatic directed path for the arc colouring `c`. -/
def MonoReachable {C : Type*} (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

/-- A stable set of a digraph: no arc joins two distinct vertices of the set in either direction. -/
def IsStable (G : Digraph V) (s : Set V) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ¬ G.Adj x y ∧ ¬ G.Adj y x

/-- `S` is a union of at most `m` stable sets. -/
def IsUnionOfStables (G : Digraph V) (S : Set V) (m : ℕ) : Prop :=
  ∃ parts : Fin m → Set V, (∀ i, IsStable G (parts i)) ∧ S = ⋃ i, parts i

/-- Every vertex has a monochromatic directed path to some vertex of `S`. -/
def AbsorbsByMonoPaths {C : Type*} (G : Digraph V) (c : V → V → C) (S : Set V) : Prop :=
  ∀ v, ∃ w ∈ S, MonoReachable G c v w

/-- For every `k`, is there `f(k)` such that every finite `k`-arc-coloured digraph has a set `S`,
a union of `f(k)` stable sets, which every vertex reaches by a monochromatic directed path? -/
@[category research open, AMS 5]
theorem monochromatic_reachability_digraphs :
    ∀ k : ℕ, ∃ f : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V) (c : V → V → Fin k),
      ∃ S : Set V, IsUnionOfStables G S f ∧ AbsorbsByMonoPaths G c S := by
  sorry

end MonochromaticReachabilityDigraphs
