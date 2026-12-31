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
# Book thickness of subdivisions

Blankenship and Oporowski conjectured that the book thickness of the graph obtained
by subdividing every edge once is bounded by a function of the book thickness of the
original graph.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/book_thickness_of_subdivisions), Book Thickness of Subdivisions.
-/

@[expose] public section

namespace BookThicknessOfSubdivisions

/-- Two edges cross relative to a linear order when their endpoints alternate. -/
def Crosses {V : Type*} (ord : V → ℕ) (a b c d : V) : Prop :=
  (ord a < ord c ∧ ord c < ord b ∧ ord b < ord d) ∨
  (ord a < ord d ∧ ord d < ord b ∧ ord b < ord c) ∨
  (ord b < ord c ∧ ord c < ord a ∧ ord a < ord d) ∨
  (ord b < ord d ∧ ord d < ord a ∧ ord a < ord c) ∨
  (ord c < ord a ∧ ord a < ord d ∧ ord d < ord b) ∨
  (ord c < ord b ∧ ord b < ord d ∧ ord d < ord a) ∨
  (ord d < ord a ∧ ord a < ord c ∧ ord c < ord b) ∨
  (ord d < ord b ∧ ord b < ord c ∧ ord c < ord a)

/-- A `k`-page book embedding: an injective placement on the spine and a page assignment
of edges such that edges on the same page do not cross. -/
def HasBookEmbedding {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ord : V → ℕ) (page : V → V → ℕ),
    Function.Injective ord ∧
    (∀ a b, G.Adj a b → page a b < k) ∧
    ∀ a b c d,
      G.Adj a b → G.Adj c d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      page a b = page c d →
      ¬ Crosses ord a b c d

/-- The book thickness is the least number of pages in a book embedding. -/
noncomputable def bookThickness {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | HasBookEmbedding G k}

/-- Vertices of the subdivision: original vertices plus one vertex per edge. -/
abbrev SubdivVertex {V : Type*} (G : SimpleGraph V) :=
  V ⊕ G.edgeSet

/-- The subdivision of `G` obtained by subdividing every edge once. -/
def subdivision {V : Type*} (G : SimpleGraph V) : SimpleGraph (SubdivVertex G) where
  Adj x y :=
    match x, y with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
    | Sum.inl v, Sum.inr e => v ∈ (e.1 : Sym2 V)
    | Sum.inr e, Sum.inl v => v ∈ (e.1 : Sym2 V)
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp_all⟩
  loopless := ⟨by
    intro x
    cases x <;> simp⟩

/--
**Book thickness of subdivisions.**

Is the book thickness of the once-subdivided graph bounded by a function of the
book thickness of the original graph?
-/
@[category research open, question, AMS 5]
theorem book_thickness_of_subdivisions :
    ∃ f : ℕ → ℕ, ∀ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : Fintype G.edgeSet),
      bookThickness (subdivision G) ≤ f (bookThickness G) := by
  sorry

/-- An edge does not cross itself under a linear order, in the alternating sense,
when its endpoints are distinct: the four endpoints are not four distinct vertices. -/
@[category test, AMS 5]
theorem crosses_irrefl {V : Type*} (ord : V → ℕ) (a _b : V) :
    ¬ (ord a < ord a) :=
  lt_irrefl _

/-- Every finite vertex type has an injective natural-number labelling. -/
@[category test, AMS 5]
theorem exists_injective_label (V : Type*) [Fintype V] :
    ∃ ord : V → ℕ, Function.Injective ord := by
  classical
  exact ⟨fun v => (Fintype.equivFin V v : ℕ), fun a b h => (Fintype.equivFin V).injective (Fin.ext h)⟩

/-- A graph with no edges has a book embedding on zero pages, once vertices are labelled injectively. -/
@[category test, AMS 5]
theorem bot_has_book_embedding (V : Type*) [Fintype V] :
    HasBookEmbedding (⊥ : SimpleGraph V) 0 := by
  classical
  obtain ⟨ord, hord⟩ := exists_injective_label V
  refine ⟨ord, fun _ _ => 0, hord, ?_, ?_⟩
  · intro a b hab
    simp at hab
  · intro a b c d hab
    simp at hab

end BookThicknessOfSubdivisions
