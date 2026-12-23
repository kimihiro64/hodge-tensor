/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LevelObstruction

/-!
# A finite collection of balls around the image of the analytic carrier
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom]
    (x : ComplexPoint X) (J H : PatchOpen X)

abbrev chartSpace := ProbeSpace (dim X.left)
abbrev fullChart := localChart X (dim X.left) x

/-- The same radius for every ball. The inner balls cover the compact
image, and the outer balls stay in the chart image of the overlap. -/
def chartWindow (s : Finset (chartSpace X)) (r : Real) :
    Opens (TopCat.of (chartSpace X)) :=
  Opens.mk (Set.iUnion (fun i : s => Metric.ball i.val (r+r)))
    (isOpen_iUnion (fun _ => Metric.isOpen_ball))

def buffered (s : Finset (chartSpace X)) (r : Real) : Prop :=
  0 < r /\
  ((chartWindow X s r : Opens (TopCat.of (chartSpace X))) : Set (chartSpace X)) <=
    Set.image (fullChart X x) (J : Set (ComplexPoint X)) /\
  forall y, Membership.mem (closure (H : Set (ComplexPoint X))) y ->
    Metric.closedBall (fullChart X x y) r <=
      ((chartWindow X s r : Opens (TopCat.of (chartSpace X))) : Set (chartSpace X))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
/-- Both the carrier and the overlap can have arbitrary topology. -/
theorem chart_window (src : (J : Set (ComplexPoint X)) <= (fullChart X x).source)
    (compact : IsCompact (closure (H : Set (ComplexPoint X))))
    (inside : closure (H : Set (ComplexPoint X)) <= (J : Set (ComplexPoint X))) :
    Exists fun s => Exists fun r => buffered X x J H s r := by
  classical
  let e := fullChart X x
  let K := Set.image e (closure (H : Set (ComplexPoint X)))
  let U := Set.image e (J : Set (ComplexPoint X))
  have op : IsOpen U := e.isOpen_image_of_subset_source J.isOpen src
  have co : IsCompact K := compact.image_of_continuousOn (e.continuousOn.mono (inside.trans src))
  have incl : K <= U := Set.image_mono inside
  refine Exists.elim (co.exists_thickening_subset_open op incl) fun t ht => ?_
  let r := t / 2
  have pos : 0 < r := half_pos ht.1
  let A (a : K) := Metric.ball a.val r
  have cover : K <= Set.iUnion A := fun y hy =>
    Set.mem_iUnion.mpr (Exists.intro (Subtype.mk y hy) (Metric.mem_ball_self pos))
  refine Exists.elim (co.elim_finite_subcover A (fun _ => Metric.isOpen_ball) cover)
    fun F hf => ?_
  let s := F.image Subtype.val
  refine Exists.intro s (Exists.intro r (And.intro pos (And.intro ?_ ?_)))
  next =>
    intro y hy
    refine Exists.elim (Set.mem_iUnion.mp hy) fun i hi => ?_
    have mem : Membership.mem K i.val := by
      refine Exists.elim (Finset.mem_image.mp i.property) fun a ha => ?_
      rw [<- ha.2]
      exact a.property
    have hit : Membership.mem (Metric.ball i.val (r+r)) y := hi
    rw [show r+r = t from add_halves t] at hit
    exact ht.2 (Metric.ball_subset_thickening mem t hit)
  next =>
    intro y hy z hz
    refine Exists.elim (Set.mem_iUnion.mp (hf (Set.mem_image_of_mem e hy))) fun a ha =>
      Exists.elim (Set.mem_iUnion.mp ha) fun h near => ?_
    let c : s := Subtype.mk a.val (Finset.mem_image_of_mem Subtype.val h)
    refine Set.mem_iUnion.mpr (Exists.intro c (Metric.mem_ball.mpr ?_))
    exact (dist_triangle z (e y) a.val).trans_lt
      (add_lt_add_of_le_of_lt (Metric.mem_closedBall.mp hz) (Metric.mem_ball.mp near))

end
end LegendreTensor.Hodge
