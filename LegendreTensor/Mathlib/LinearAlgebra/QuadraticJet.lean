/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring.Basic

/-!
# Binary quadratic terms and the dimension of their contribution

A matrix acts on a vector t and gives the quadratic form det(t, M t).
Contraction of two such forms recovers the trace-free contribution to
the corresponding row measurement. The calculation also keeps track of
a quadratic coordinate change and a linear change in the local frame.

For a family with linear observation f and retained data j, count the
output modulo a known subspace A. If the ambiguity of j is already in A,
one can work on the retained space and remove exactly the overlap with A.
-/

set_option autoImplicit false

namespace QuadraticJet

section Local

variable {R : Type*} [CommRing R]

/-- A binary quadratic with coefficients of x^2, xy and y^2, in order. -/
def evaluate (q : Prod R (Prod R R)) (x y : R) : R :=
  q.1 * x ^ 2 + q.2.1 * x * y + q.2.2 * y ^ 2

/-- The determinant form of a matrix in row-major order. -/
def symbol (a b c d : R) : Prod R (Prod R R) := (c, d - a, -b)

/-- The determinant tested on an arbitrary vector, over any commutative ring. -/
theorem evaluate_symbol (a b c d x y : R) :
    evaluate (symbol a b c d) x y = x * (c * x + d * y) - y * (a * x + b * y) := by
  unfold evaluate symbol
  dsimp
  ring1

/-- Twice the contraction by the inverse alternating form. -/
def contract (p q : Prod R (Prod R R)) : Prod R R :=
  (2 * q.1 - p.2.1, q.2.1 - 2 * p.2.2)

/-- Twice the first row of the first matrix plus twice the second row
of the second matrix, corrected by the two traces. -/
theorem contract_symbol (a b c d e f g h : R) :
    contract (symbol a b c d) (symbol e f g h) =
      (2 * (a + g) - (a + d), 2 * (b + h) - (e + h)) := by
  apply Prod.ext <;> simp only [contract, symbol] <;> ring1

/-- The two components of the quadratic part of
(y + Q, -x - P) multiplied by a unit with linear term r x + s y.
Here P and Q are the two components of the quadratic coordinate change. -/
def correction (p q : Prod R (Prod R R)) (r s : R) :
    Prod (Prod R (Prod R R)) (Prod R (Prod R R)) :=
  ((q.1, q.2.1 + r, q.2.2 + s), (-p.1 - r, -p.2.1 - s, -p.2.2))

/-- Evaluation identifies both components and fixes the signs. -/
theorem evaluate_correction (p q : Prod R (Prod R R)) (r s x y : R) :
    (evaluate (correction p q r s).1 x y, evaluate (correction p q r s).2 x y) =
      (evaluate q x y + y * (r * x + s * y), -evaluate p x y - x * (r * x + s * y)) := by
  apply Prod.ext <;> simp only [evaluate, correction] <;> ring1

/-- Only the linear part of the Jacobian determinant and three
copies of the frame change remain after contraction. -/
theorem contract_correction (p q : Prod R (Prod R R)) (r s : R) :
    contract (correction p q r s).1 (correction p q r s).2 =
      (-(2 * p.1 + q.2.1) - 3 * r, -(p.2.1 + 2 * q.2.2) - 3 * s) := by
  apply Prod.ext <;> simp only [contract, correction] <;> ring1

end Local

section Rank

open Module

variable {K E J T : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup J] [Module K J] [AddCommGroup T] [Module K T]
    [FiniteDimensional K E] [FiniteDimensional K T]
    (f : LinearMap (RingHom.id K) E T) (j : LinearMap (RingHom.id K) E J)
    (A : Submodule K T)

/-- Count the joint output without counting two representatives of
the same retained value twice. The last term on the left counts the
retained values whose observation is already available in A. -/
theorem finrank_observed (amb : j.ker <= Submodule.comap f A) :
    finrank K (max f.range A : Submodule K T) + finrank K (Submodule.map j (Submodule.comap f A)) =
      finrank K A + finrank K j.range := by
  have rel (g : LinearMap (RingHom.id K) E J)
      (h : g.ker <= Submodule.comap f A) :
      finrank K (Submodule.map g (Submodule.comap f A)) + finrank K g.ker =
        finrank K (Submodule.comap f A) := by
    have t := (g.domRestrict (Submodule.comap f A)).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at t
    exact t
  have rj := rel j amb
  have rf := (f.domRestrict (Submodule.comap f A)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe (LinearMap.ker_le_comap (p := A) f)).finrank_eq] at rf
  have h := Submodule.finrank_sup_add_finrank_inf_eq f.range A
  have jf := j.finrank_range_add_finrank_ker
  have ff := f.finrank_range_add_finrank_ker
  omega

/-- The test for containing a prescribed subspace retains the direction
of that subspace. Knowing only its dimension would be insufficient. -/
theorem contains_iff (amb : j.ker <= Submodule.comap f A) (D : Submodule K T) :
    D <= max f.range A <->
      finrank K (max (max f.range A) D : Submodule K T) +
        finrank K (Submodule.map j (Submodule.comap f A)) <=
          finrank K A + finrank K j.range := by
  rw [<- finrank_observed f j A amb, Nat.add_le_add_iff_right]
  constructor
  next =>
    intro h
    rw [sup_eq_left.mpr h]
  next =>
    intro h
    exact sup_eq_left.mp (Submodule.eq_of_le_of_finrank_le le_sup_left h).symm

end Rank

end QuadraticJet
