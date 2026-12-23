/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import DyadicChartNet

/-!
# Barycentric coordinates for the finite nerve on the closed carrier
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom]
    (x : ComplexPoint X) (H : PatchOpen X)
    (r : Real) (m : Nat) (F : Finset (gridLabel X))

def activeNear (v : F -> Real) (z : chartSpace X) : Prop :=
  forall i, 0 < v i -> dist z (gridCenter X m i.val) < r / 2

/-- A simplex is allowed when the active balls have a common point
on the chart image of the closed carrier. -/
def chartNerve : Set (F -> Real) :=
  fun v => (forall i, 0 <= v i) /\ Finset.univ.sum v = 1 /\
    Exists fun y => Membership.mem (closure (H : Set (ComplexPoint X))) y /\
      activeNear X r m F v (fullChart X x y)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4800 in
/-- One continuous choice of coordinates. No tie breaking is required
when a point lies in several balls or on the boundary of a ball. -/
theorem chart_weights (cover : coversChart X x H r m F)
    (q : ContinuousMap H (chartSpace X)) (eq : forall y : H, q y = fullChart X x y.val) :
    Exists fun a : ContinuousMap H (chartNerve X x H r m F) =>
      forall y : H, activeNear X r m F (a y).val (q y) := by
  let w (i : F) (y : H) := Max.max (0 : Real) (r / 2 - dist (q y) (gridCenter X m i.val))
  let t (y : H) := Finset.univ.sum (fun i => w i y)
  have nn (i : F) (y : H) : 0 <= w i y := le_max_left _ _
  have pos (y : H) : 0 < t y := by
    refine Exists.elim (cover _ (subset_closure y.property)) fun i hi => ?_
    rw [<- eq y] at hi
    exact Finset.sum_pos' (fun j _ => nn j y)
      (Exists.intro i (And.intro (Finset.mem_univ _) ((sub_pos.mpr hi).trans_le (le_max_right _ _))))
  have cw (i : F) : Continuous (w i) :=
    continuous_const.max (continuous_const.sub (q.continuous.dist continuous_const))
  have ct : Continuous t := continuous_finsetSum Finset.univ (fun i _ => cw i)
  let u (y : H) (i : F) := w i y / t y
  have cu : Continuous u :=
    continuous_pi (fun i => (cw i).div ct (fun y => (pos y).ne'))
  have active (y : H) : activeNear X r m F (u y) (q y) := by
    intro i hi
    by_contra far
    have zero : w i y = 0 := max_eq_left (sub_nonpos.mpr (not_lt.mp far))
    change 0 < w i y / t y at hi
    rw [zero, zero_div] at hi
    exact lt_irrefl _ hi
  have good (y : H) : Membership.mem (chartNerve X x H r m F) (u y) := by
    refine And.intro (fun i => div_nonneg (nn i y) (pos y).le) (And.intro ?_ ?_)
    next =>
      unfold u
      rw [<- Finset.sum_div]
      exact div_self (pos y).ne'
    next =>
      refine Exists.intro y.val (And.intro (subset_closure y.property) ?_)
      rw [<- eq y]
      exact active y
  exact Exists.intro (ContinuousMap.mk (fun y => Subtype.mk (u y) (good y))
    (cu.subtype_mk good)) active

end
end LegendreTensor.Hodge
