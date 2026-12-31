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
# Wall-Sun-Sun primes

A prime p is a Wall-Sun-Sun prime if p^2 divides the Fibonacci number whose index is the
rank of apparition of p, the smallest positive index m such that p divides F_m.
It is conjectured that such primes exist.

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Wall%E2%80%93Sun%E2%80%93Sun_prime)
-/

@[expose] public section

namespace WallSunSunPrimes

/-- The rank of apparition of `p`: the smallest positive index `m` with `p ∣ F_m`. -/
noncomputable def rankOfApparition (p : Nat) : Nat :=
  sInf { m : Nat | 0 < m ∧ p ∣ Nat.fib m }

/-- `p` is a Wall-Sun-Sun prime. -/
def IsWallSunSunPrime (p : Nat) : Prop :=
  p.Prime ∧ p ^ 2 ∣ Nat.fib (rankOfApparition p)

/--
**Wall-Sun-Sun primes.**

Do there exist Wall-Sun-Sun primes?
-/
@[category research open, question, AMS 11]
theorem wall_sun_sun_primes : exists p : Nat, IsWallSunSunPrime p := by
  sorry

/-- The rank of apparition of 2 is positive, since 2 divides F_3 = 2. -/
@[category test, AMS 11]
theorem two_dvd_fib_three : 2 ∣ Nat.fib 3 := by
  decide

/-- 2 is prime. -/
@[category test, AMS 11]
theorem two_prime : Nat.Prime 2 := by
  decide

/-- 4 does not divide F_3. -/
@[category test, AMS 11]
theorem four_not_dvd_fib_three : ¬ 4 ∣ Nat.fib 3 := by
  decide

end WallSunSunPrimes
