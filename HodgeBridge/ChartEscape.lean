/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LocalCrossing

/-!
# An unused chart coordinate lets a level reach beyond a small patch
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (A : Closeds X.left) (p : Nat)
    (T : Opens (TopCat.of (ComplexPoint X))) (q : ContinuousMap T (ProbeSpace p))

/-- Every neighborhood of a level admits a connected open crossing
from t to the exterior of the patch, inside the current domain. -/
def canExit : Prop :=
  forall t : T, forall D : Set (ProbeSpace p), IsOpen D -> Membership.mem D (q t) ->
    Exists fun G : Opens (TopCat.of (ComplexPoint X)) =>
      G <= outside X A /\ Membership.mem G t.val /\
      IsPreconnected (G : Set (ComplexPoint X)) /\
      (forall y : T, Membership.mem G y.val -> Membership.mem D (q y)) /\
      Exists fun N : Opens (TopCat.of (ComplexPoint X)) =>
        (forall y, Membership.mem N y -> Not (Membership.mem T y)) /\
        Exists fun w => Membership.mem N w /\ Membership.mem G w

variable {d : Nat} (e : OpenPartialHomeomorph (ComplexPoint X) (Fin d -> Complex))
    (c : Fin d -> Complex) (r R : Real) (i : Fin p -> Fin d)

private def projection : LinearMap (RingHom.id Real) (Fin d -> Complex) (ProbeSpace p) where
  toFun w j := w (i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem move_coordinate (lt : r < R)
    (j : Fin d) (free : forall a, Not (i a = j))
    (w : Fin d -> Complex) (mem : Membership.mem (Metric.ball c r) w) :
    Exists fun u : Fin d -> Complex => Membership.mem (Metric.ball c R) u /\
      Not (Membership.mem (Metric.closedBall c r) u) /\
      projection p i u = projection p i w := by
  have rp : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp mem)
  refine Exists.elim (exists_between lt) fun s hs => ?_
  let u := Function.update w j (c j + (s : Complex))
  have eq : dist (u j) (c j) = s := by
    unfold u
    rw [Function.update_self, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (rp.trans hs.1)]
  refine Exists.intro u (And.intro ?_ (And.intro ?_ ?_))
  next =>
    rw [Metric.mem_ball, dist_pi_lt_iff (rp.trans lt)]
    intro a
    by_cases same : a = j
    next => rw [same, eq]; exact hs.2
    next =>
      unfold u
      rw [Function.update_of_ne same]
      exact ((dist_pi_lt_iff rp).mp (Metric.mem_ball.mp mem) a).trans lt
  next =>
    intro h
    have near := (Metric.mem_closedBall.mp h).trans_lt hs.1
    have bad := (dist_pi_lt_iff (rp.trans hs.1)).mp near j
    exact (ne_of_lt bad) eq
  next =>
    funext a
    change u (i a) = w (i a)
    unfold u
    rw [Function.update_of_ne (free a)]

set_option maxHeartbeats 1400000 in
/-- The patch need not be a ball. It fits in a smaller concentric
ball and the larger one lies inside the chart in the given domain. -/
theorem chart_exit (lt : r < R)
    (outer : forall w, Membership.mem (Metric.ball c R) w ->
      Membership.mem e.target w /\ Membership.mem (outside X A) (e.symm w))
    (inner : forall y : T, Membership.mem e.source y.val /\
      Membership.mem (Metric.ball c r) (e y.val))
    (coords : forall y a, q y a = e y.val (i a))
    (j : Fin d) (free : forall a, Not (i a = j)) : canExit X A p T q := by
  intro t D op hit
  refine Exists.elim (Metric.isOpen_iff.mp op _ hit) fun eps hs => ?_
  let f := projection p i
  have cont : Continuous f := continuous_pi (fun a => continuous_apply (i a))
  have value (y : T) : q y = f (e y.val) := funext (coords y)
  let B := Metric.ball c R
  let L := Metric.ball (q t) eps
  let P := Inter.inter B (Set.preimage f L)
  have sub : P <= e.target := fun _ h => (outer _ h.1).1
  have opP : IsOpen P := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage cont)
  have cv : Convex Real P := (convex_ball _ _).inter ((convex_ball _ _).linear_preimage f)
  have on : Membership.mem P (e t.val) := by
    refine And.intro (Metric.mem_ball.mpr ((Metric.mem_ball.mp (inner t).2).trans lt)) ?_
    change Membership.mem L (f (e t.val))
    rw [<- value]
    exact Metric.mem_ball_self hs.1
  let G : Opens (TopCat.of (ComplexPoint X)) :=
    Opens.mk (Set.image e.symm P) (e.symm.isOpen_image_of_subset_source opP sub)
  have back (y : T) (hy : Membership.mem G y.val) : Membership.mem D (q y) := by
    refine Exists.elim hy fun w hw => ?_
    have eq : e y.val = w := by rw [<- hw.2, e.right_inv (sub hw.1)]
    rw [value, eq]
    exact hs.2 hw.1.2
  have inc : G <= outside X A := by
    intro y hy
    refine Exists.elim hy fun w hw => ?_
    rw [<- hw.2]
    exact (outer w hw.1.1).2
  have conn : IsPreconnected (G : Set (ComplexPoint X)) :=
    cv.isPreconnected.image e.symm (e.symm.continuousOn.mono sub)
  refine Exists.intro G (And.intro inc (And.intro
    (Exists.intro (e t.val) (And.intro on (e.left_inv (inner t).1)))
    (And.intro conn (And.intro back ?_))))
  let N : Opens (TopCat.of (ComplexPoint X)) :=
    Opens.mk (Inter.inter e.source (Set.preimage e (Set.compl (Metric.closedBall c r))))
      (e.isOpen_inter_preimage Metric.isClosed_closedBall.isOpen_compl)
  refine Exists.intro N (And.intro ?_ ?_)
  next =>
    intro y hn ht
    exact hn.2 (Metric.mem_closedBall.mpr (Metric.mem_ball.mp (inner (Subtype.mk y ht)).2).le)
  next =>
    refine Exists.elim (move_coordinate p c r R i lt j free _ (inner t).2) fun u hu => ?_
    have huP : Membership.mem P u := by
      refine And.intro hu.1 ?_
      change Membership.mem L (projection p i u)
      rw [hu.2.2]
      exact on.2
    refine Exists.intro (e.symm u) (And.intro (And.intro (e.map_target (sub huP)) ?_)
      (Exists.intro u (And.intro huP rfl)))
    change Not (Membership.mem (Metric.closedBall c r) (e (e.symm u)))
    rw [e.right_inv (sub huP)]
    exact hu.2.1

end
end LegendreTensor.Hodge
