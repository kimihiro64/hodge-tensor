/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import OddPivot

/-!
# One marked level and its exact signed error
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

variable (A : Closeds X.left) (z : X.left) (a : linkClass X p (Min.min V U))


open scoped Classical

variable {n : Nat} (f : V -> Complex) (y : V) (t : Fin n -> V)
    (b : outsideImage X p A) (u : Fin n -> outsideImage X p A)
    (w : Fin n -> Int) (j : Fin n)

/-- A single signed reading. Center before weighting. The common
linear probe may be chosen after the lifts, weights and level. -/
def markedError (L : LinearMap (RingHom.id Rat) (outsideImage X p A) Real) : Real :=
  Finset.univ.sum fun i => (w i : Real) *
    (((if f (t i) = f (t j) then 1 else 0) -
      (if f y = f (t j) then 1 else 0)) - L (u i - b))

def markedAlone : Prop :=
  Not (f y = f (t j)) /\ forall i, Not (i = j) -> Not (f (t i) = f (t j))

/-- An isolated marked level retains the entire coefficient.
This is an exact calculation of the signed sum, without absolute
values on its individual terms. -/
theorem isolated_error (zero : liftSum X p A b u w = 0)
    (alone : markedAlone X V f y t j)
    (L : LinearMap (RingHom.id Rat) (outsideImage X p A) Real) :
    markedError X p V A f y t b u w j L = (w j : Real) := by
  have kill := congrArg L zero
  rw [liftSum_apply, map_sum, map_zero] at kill
  simp only [map_zsmul, zsmul_eq_mul] at kill
  unfold markedError
  simp only [ite_eq_right alone.1, sub_zero, mul_sub, Finset.sum_sub_distrib, kill]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  next => simp
  next =>
    intro i _ ne
    simp [alone.2 i ne]

/-- No common probe can beat unit error modulo two on an isolated
odd mark. The even correction is unrestricted. -/
theorem isolated_floor (zero : liftSum X p A b u w = 0) (odd : Odd (w j))
    (alone : markedAlone X V f y t j)
    (L : LinearMap (RingHom.id Rat) (outsideImage X p A) Real) (k : Int) :
    1 <= abs (markedError X p V A f y t b u w j L - 2 * k) := by
  rw [isolated_error X p V A f y t b u w j zero alone]
  have h : 1 <= abs (w j - 2 * k) := by
    have ne : Not (w j = 2 * k) := fun he =>
      Int.not_even_iff_odd.mpr odd (Exists.intro k (by rw [he, two_mul]))
    have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
    omega
  exact_mod_cast h

/-- For each tuple it suffices to find one marked relation whose
signed error is strictly below one modulo two. -/
def oneMark : Prop :=
  Exists fun w : Fin n -> Int => liftSum X p A b u w = 0 /\
    Exists fun j : Fin n => Odd (w j) /\
      Exists fun L : LinearMap (RingHom.id Rat) (outsideImage X p A) Real =>
        Exists fun k : Int => abs (markedError X p V A f y t b u w j L - 2 * k) < 1

theorem repeated_mark (test : oneMark X p V A f y t b u) :
    Exists fun j => f y = f (t j) \/
      Exists fun i => Not (i = j) /\ f (t i) = f (t j) := by
  refine Exists.elim test fun w hw => Exists.elim hw.2 fun j hj =>
    Exists.elim hj.2 fun L hl => Exists.elim hl fun k hk => Exists.intro j ?_
  by_contra! miss
  exact (not_lt_of_ge (isolated_floor X p V A f y t b u w j hw.1 hj.1 miss L k)) hk

end
end LegendreTensor.Hodge
