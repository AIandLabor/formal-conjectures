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
# Geometric thickness of graphs of thickness two

The thickness of a graph is the least number of planar subgraphs whose union is the graph.
The geometric thickness is the least number of layers in a straight-line drawing whose edges
are assigned to layers so that no two edges on the same layer cross.

Eppstein showed that there are graphs of thickness three with arbitrarily large geometric
thickness. It remains open whether graphs of thickness two have bounded geometric thickness.

*References:*
* D. Eppstein, *Separating thickness from geometric thickness*, Contemp. Math. 342 (2004), 75--86.
  [arXiv:math/0204252](https://arxiv.org/abs/math/0204252)
-/

@[expose] public section

open SimpleGraph

namespace GeometricThicknessBiplanar

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A straight-line planar drawing, used for planarity via Fáry's theorem. -/
def HasPlanarDrawing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → Plane, Function.Injective p ∧
    (∀ a b v, G.Adj a b → p v ∈ segment ℝ (p a) (p b) → v = a ∨ v = b) ∧
    (∀ a b c d, G.Adj a b → G.Adj c d → ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      ∀ x ∈ segment ℝ (p a) (p b), x ∈ segment ℝ (p c) (p d) →
        ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = p v)

/-- The spanning subgraph of edges of one colour. -/
def colorClass {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin k) (i : Fin k) :
    SimpleGraph (Fin n) :=
  { Adj := fun a b => G.Adj a b ∧ c s(a, b) = i
    symm := ⟨fun a b h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
    loopless := ⟨fun a h => h.1.ne rfl⟩ }

/-- Thickness at most `k`: the edges can be coloured with `k` colours so that each colour class
is planar. -/
def ThicknessAtMost {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Sym2 (Fin n) → Fin k, ∀ i, HasPlanarDrawing (colorClass G c i)

/-- Two edges cross in a drawing when their segments meet at a point that is not a shared
endpoint. -/
def EdgesCross {n : ℕ} (p : Fin n → Plane) (a b c d : Fin n) : Prop :=
  ∃ x ∈ segment ℝ (p a) (p b), x ∈ segment ℝ (p c) (p d) ∧
    ¬ ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = p v

/-- Geometric thickness at most `k`: one straight-line placement and a `k`-colouring of the
edges such that equally coloured edges do not cross. -/
def GeometricThicknessAtMost {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ p : Fin n → Plane, Function.Injective p ∧
    (∀ a b v, G.Adj a b → p v ∈ segment ℝ (p a) (p b) → v = a ∨ v = b) ∧
    ∃ c : Sym2 (Fin n) → Fin k,
      ∀ a b c' d, G.Adj a b → G.Adj c' d → c s(a, b) = c s(c', d) →
        ¬ ((a = c' ∧ b = d) ∨ (a = d ∧ b = c')) →
        ¬ EdgesCross p a b c' d

/--
**Geometric thickness of thickness-two graphs.**

Is there a constant `C` such that every graph of thickness at most two has geometric thickness
at most `C`?
-/
@[category research open, question, AMS 5 52]
theorem geometric_thickness_biplanar :
    ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ThicknessAtMost G 2 → GeometricThicknessAtMost G C := by
  sorry

/-- The empty graph is planar. -/
@[category test, AMS 5]
theorem bot_hasPlanarDrawing (n : ℕ) : HasPlanarDrawing (⊥ : SimpleGraph (Fin n)) := by
  refine ⟨fun i => EuclideanSpace.single 0 (i.1 : ℝ), ?_, ?_, ?_⟩
  · intro i j h
    have : (i.1 : ℝ) = j.1 := by
      simpa using congrArg (fun x : Plane => x 0) h
    exact Fin.ext (Nat.cast_injective this)
  · intro a b v hab
    exact hab.elim
  · intro a b c d hab
    exact hab.elim

/-- The empty graph has thickness at most two. -/
@[category test, AMS 5]
theorem bot_thicknessAtMost_two (n : ℕ) : ThicknessAtMost (⊥ : SimpleGraph (Fin n)) 2 := by
  refine ⟨fun _ => 0, ?_⟩
  intro i
  have h : colorClass (⊥ : SimpleGraph (Fin n)) (fun _ => 0) i = ⊥ := by
    ext a b
    simp [colorClass]
  simpa [h] using bot_hasPlanarDrawing n

/-- A segment meets itself. -/
@[category test, AMS 52]
theorem segment_self_mem (p q : Plane) : p ∈ segment ℝ p q :=
  left_mem_segment ℝ p q

/-- Thickness at most two is monotone in the empty case. -/
@[category test, AMS 5]
theorem bot_zero_thickness : ThicknessAtMost (⊥ : SimpleGraph (Fin 0)) 2 :=
  bot_thicknessAtMost_two 0

end GeometricThicknessBiplanar
