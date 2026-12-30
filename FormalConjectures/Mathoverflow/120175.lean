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
# Mathoverflow 120175

Let $F$ be an infinite field and $n \in \mathbb{N}$. Consider a polynomial map
$f: F^n \to F^n$ defined by $f(x_1, \dots, x_n) = (p_1(x_1, \dots, x_n), \dots, p_n(x_1, \dots, x_n))$.
The map is said to be finite if the corresponding ring homomorphism $F[x_1, \dots, x_n] \to
F[x_1, \dots, x_n]$ induced by $x_i \mapsto p_i$ is a finite extension of rings.
It is conjectured that if $F$ is an infinite field and $f$ is a finite polynomial map that is not
surjective, then the set of values missed by $f$, $F^n \setminus f(F^n)$, is infinite.

*References:*
- [mathoverflow/120175](https://mathoverflow.net/questions/120175), asked by user
  [*S. Carnahan*](https://mathoverflow.net/users/12660/s-carnahan).
-/

@[expose] public section

namespace Mathoverflow120175

open MvPolynomial

/--
Let $F$ be an infinite field. If $f: F^n \to F^n$ is a finite polynomial map that is not
surjective, then the image $f(F^n)$ misses infinitely many points in $F^n$.
-/
@[category research open, AMS 13 14]
theorem mathoverflow_120175 {F : Type*} [Field F] [Infinite F] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) F)
    (hf : RingHom.Finite ((MvPolynomial.aeval (fun i => f i)).toRingHom :
      MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F))
    (h_not_surj : ¬ Function.Surjective (fun (x : Fin n → F) i => aeval x (f i))) :
    Set.Infinite (Set.univ \ Set.range (fun (x : Fin n → F) i => aeval x (f i))) := by
  sorry

/--
A simple test case: The identity map on an infinite field is surjective, so it misses no points.
This confirms the hypothesis is vacuously true for the identity map.
-/
@[category test, AMS 14]
theorem identity_map_surjective {F : Type*} [Field F] [Infinite F] :
    Function.Surjective (fun (x : Fin 1 → F) i => x i) := by
  intro y
  exact ⟨y, rfl⟩

end Mathoverflow120175
