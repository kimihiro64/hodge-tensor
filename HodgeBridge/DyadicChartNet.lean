/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ChartDetection

/-!
# A common binary scale for all labels of the compact chart image
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom]
    (x : ComplexPoint X) (H : PatchOpen X)

abbrev gridLabel := Fin (dim X.left) -> Prod Int Int

def gridCenter (m : Nat) (c : gridLabel X) : chartSpace X :=
  fun i => Complex.mk (((c i).1 : Real) / 2^m) (((c i).2 : Real) / 2^m)

def coversChart (r : Real) (m : Nat) (F : Finset (gridLabel X)) : Prop :=
  forall y, Membership.mem (closure (H : Set (ComplexPoint X))) y ->
    Exists fun i : F => dist (fullChart X x y) (gridCenter X m i.val) < r / 2

def leastChartNet (r : Real) (m : Nat) (F : Finset (gridLabel X)) : Prop :=
  1 / (2 : Real)^m < (r / 2) / 2 /\ coversChart X x H r m F /\
  forall G, coversChart X x H r m G -> F.card <= G.card

set_option maxHeartbeats 1200000 in
omit [Smooth X.hom] in
theorem round_chart (m : Nat) (z : chartSpace X) :
    Exists fun c => dist z (gridCenter X m c) <=
      1 / (2 : Real)^m + 1 / (2 : Real)^m := by
  let D := (2 : Real)^m
  have pos : 0 < D := pow_pos zero_lt_two m
  let L (u : Real) := Int.floor (u * D)
  have err (u : Real) : abs (u - (L u : Real) / D) <= 1 / D := by
    have eq : u - (L u : Real) / D = (u * D - (L u : Real)) / D := by
      rw [sub_div, mul_div_assoc, div_self pos.ne', mul_one]
    rw [eq, abs_div, abs_of_pos pos]
    apply div_le_div_of_nonneg_right _ pos.le
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le (u * D)))]
    exact (Int.fract_lt_one (u * D)).le
  refine Exists.intro (fun i => Prod.mk (L (z i).re) (L (z i).im)) ?_
  have nn := (div_pos zero_lt_one pos).le
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (add_nonneg nn nn)).mpr fun i => ?_
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (err (z i).re) (err (z i).im))

set_option maxHeartbeats 1500000 in
/-- At every sufficiently fine binary scale, minimize the number of
labels among covers of the entire closed carrier at this radius. -/
theorem chart_net_at (compact : IsCompact (closure (H : Set (ComplexPoint X))))
    (src : closure (H : Set (ComplexPoint X)) <= (fullChart X x).source)
    (r : Real) (m : Nat) (mesh : 1 / (2 : Real)^m < (r / 2) / 2) :
    Exists fun F => leastChartNet X x H r m F := by
  classical
  let e := fullChart X x
  let K := Set.image e (closure (H : Set (ComplexPoint X)))
  have co : IsCompact K := compact.image_of_continuousOn (e.continuousOn.mono src)
  let A (c : gridLabel X) := Metric.ball (gridCenter X m c) (r / 2)
  have cover : K <= Set.iUnion A := by
    intro z _
    refine Exists.elim (round_chart X m z) fun c hc =>
      Set.mem_iUnion.mpr (Exists.intro c (Metric.mem_ball.mpr (hc.trans_lt ?_)))
    exact (add_lt_add mesh mesh).trans_eq (add_halves (r / 2))
  refine Exists.elim (co.elim_finite_subcover A (fun _ => Metric.isOpen_ball) cover)
    fun F hf => ?_
  have ok : coversChart X x H r m F := by
    intro y hy
    refine Exists.elim (Set.mem_iUnion.mp (hf (Set.mem_image_of_mem e hy))) fun c hc =>
      Exists.elim (Set.mem_iUnion.mp hc) fun h near => ?_
    exact Exists.intro (Subtype.mk c h) (Metric.mem_ball.mp near)
  let P (n : Nat) := Exists fun G => coversChart X x H r m G /\ G.card = n
  have someNet : Exists P := Exists.intro F.card (Exists.intro F (And.intro ok rfl))
  refine Exists.elim (Nat.find_spec someNet) fun G hG =>
    Exists.intro G (And.intro mesh (And.intro hG.1 ?_))
  intro L hL
  rw [hG.2]
  exact Nat.find_min' someNet (Exists.intro L (And.intro hL rfl))

theorem dyadic_chart_net (compact : IsCompact (closure (H : Set (ComplexPoint X))))
    (src : closure (H : Set (ComplexPoint X)) <= (fullChart X x).source)
    (r : Real) (pos : 0 < r) :
    Exists fun m => Exists fun F => leastChartNet X x H r m F := by
  refine Exists.elim (exists_pow_lt_of_lt_one (half_pos (half_pos pos))
    (half_lt_self (zero_lt_one : (0 : Real) < 1))) fun m hm => ?_
  rw [div_pow, one_pow] at hm
  exact Exists.intro m (chart_net_at X x H compact src r m hm)

end
end LegendreTensor.Hodge
