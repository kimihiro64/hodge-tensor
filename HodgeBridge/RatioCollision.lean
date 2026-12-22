/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CompactReadings
import ProductCut

/-!
# Sharp obstruction to every pole-free boundary quotient
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (k : Nat) (A : Closeds X.left) (z : X.left)
    (v : AmbientClass X (2*p)) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)
    (U V : Opens (TopCat.of (ComplexPoint X))) (reach : outside X A <= Max.max V U)
    (quiet : transitionOnly p U V (onUnion X p U V v))
    (t : ContinuousMap V Complex) (w : ContinuousMap V Real)
    (move : ContinuousMap (Prod V Complex) V) (r : Real) (collar : diskCollar U V t w move r)
    (mark : forall y : V, w y = 0 ->
      Membership.mem (pointClosed X z : Set X.left) (Point.underlying (X := X) y.val))
    (O : X.left.Opens) (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4800 in
include hp hz unit reach quiet collar mark in
/-- The threshold is pointwise on the actual circles. No uniform
margin and no control of the denominator elsewhere are required. -/
theorem ratio_drop (h : ContinuousMap (rimEnds X V t w r) Complex)
    (mem : Membership.mem (rimRatios X O V t w r inside) h)
    (fit : forall y : markedRim X V t w r, Norm.norm (h (stoneCechUnit y) - t y.val) < r) :
    Exists fun D : Closeds X.left =>
      D <= pointClosed X z /\ codimAtLeast X (k+1) D /\
      vanishesOff X p v (Max.max A D) /\
      Module.finrank Rat (outsideImage X p (Max.max A D)) <
        Module.finrank Rat (outsideImage X p A) /\
      (k+1 = p ->
        let x := patchPush X p A u
        Exists fun y : X.left => Membership.mem (D : Set X.left) y /\
          Exists fun h : Order.coheight y = p => Not (componentPeriod X p y h x = 0) /\
            scalarRepair X p x /\ patchSaving X p x) := by
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  refine Exists.elim (extend_ratio X O V t w r inside h mem) fun s hs =>
    Exists.elim hs fun q hq => ?_
  have close : circleFit V t w r q := by
    intro y wy ty
    let a : markedRim X V t w r := Subtype.mk y (And.intro wy ty)
    change Norm.norm (q a.val - t a.val) < r
    rw [hq.2.2 a]
    exact fit a
  let D := markedCut X V w q
  let x := patchPush X p A u
  have sub : D <= pointClosed X z :=
    (marked_proper X z U V t w move r q collar close mark hq.1).1
  have depth := marked_depth X k z U V t w move r q collar close mark hq.1 hz
  have zero := marked_vanish X U V t w move r q collar close p hp A reach v quiet
  have no : Not (Membership.mem (outsideImage X p (Max.max A D)) x) :=
    fun h => one_ne_zero (unit.symm.trans (zero _ h))
  have strict : outsideImage X p (Max.max A D) < outsideImage X p A :=
    lt_of_le_not_ge (outsideImage_anti X p le_sup_left)
      (fun back => no (back (show Membership.mem (outsideImage X p A) x from Exists.intro u rfl)))
  refine Exists.intro D (And.intro sub (And.intro depth (And.intro zero (And.intro
    (Submodule.finrank_lt_finrank_of_lt strict) ?_))))
  intro last
  have deep := weaken_depth X last.ge depth
  have block : Not (representedIn (2*p) (outside X D) Top.top x) := by
    intro lift
    refine Exists.elim ((refine_iff_image X p A D deep u).mpr lift.choose_spec)
      fun i hi => Exists.elim hi fun d h => no (Exists.intro d ?_)
    exact (patchPush_refine X p le_sup_left d).symm.trans (congrArg (patchPush X p A) h)
  refine Exists.elim (detect_inside X p D deep x block) fun y hy =>
    Exists.elim hy.2 fun h hit => ?_
  have pay := (price_component X p x y h hit).2
  exact Exists.intro y (And.intro hy.1 (Exists.intro h (And.intro hit
    (And.intro pay (scalarRepair.saving X p x pay)))))

variable (stable : stableBelow X p k A)

set_option maxHeartbeats 1200000 in
include hp hz unit reach quiet collar mark stable in
/-- Even if the boundary is noncompact, some actual point incurs
error at least the full radius. The zero reading attains this cost. -/
theorem ratio_price (h : ContinuousMap (rimEnds X V t w r) Complex)
    (mem : Membership.mem (rimRatios X O V t w r inside) h) :
    Exists fun y : markedRim X V t w r =>
      Norm.norm ((0 : Complex) - t y.val) = r /\
      r <= Norm.norm (h (stoneCechUnit y) - t y.val) := by
  by_contra no
  have fit (y : markedRim X V t w r) : Norm.norm (h (stoneCechUnit y) - t y.val) < r := by
    apply lt_of_not_ge
    intro le
    apply no
    exact Exists.intro y (And.intro (by rw [zero_sub, norm_neg, y.property.2]) le)
  refine Exists.elim (ratio_drop X p hp k A z v hz u unit U V reach quiet t w move r
    collar mark O inside h mem fit) fun D hd => ?_
  exact (drop_iff_unstable X p k A).mp
    (Exists.intro D (And.intro hd.2.1 hd.2.2.2.1)) stable

set_option maxHeartbeats 1600000 in
include hp hz unit reach quiet collar mark stable in
/-- The same pair works against all quotient limits whose
conjugates also lie in the closure. Its two phase values are different. -/
theorem ratio_collision :
    Exists fun a : rimEnds X V t w r => Exists fun b : rimEnds X V t w r =>
      Not (endPhase X V t w r a = endPhase X V t w r b) /\
      forall h, Membership.mem (rimClosure X O V t w r inside) h ->
        Membership.mem (rimClosure X O V t w r inside) (star h) -> h a = h b := by
  by_contra no
  have sep : distinguishesPhase X O V t w r inside := by
    intro a b diff
    by_contra noH
    refine no (Exists.intro a (Exists.intro b (And.intro diff ?_)))
    intro h hh hs
    by_contra ne
    exact noH (Exists.intro h (And.intro hh (And.intro hs ne)))
  let T := rimEnds X V t w r
  let L := rimRatios X O V t w r inside
  let P := endPhase X V t w r
  have approx : Membership.mem (closure (L : Set (ContinuousMap T Complex))) P := by
    rw [<- Subalgebra.topologicalClosure_coe]
    exact phase_from_pairs X O V t w r inside sep
  refine Exists.elim (Metric.mem_closure_iff.mp approx r collar.1) fun h hh =>
    Exists.elim (ratio_price X p hp k A z v hz u unit U V reach quiet t w move r
      collar mark O inside stable h hh.1) fun y hy => ?_
  have close : dist (h (stoneCechUnit y)) (P (stoneCechUnit y)) < r :=
    (ContinuousMap.dist_apply_le_dist _).trans_lt ((dist_comm h P).trans_lt hh.2)
  unfold P at close
  rw [endPhase_value, dist_eq_norm] at close
  exact (not_lt_of_ge hy.2) close

end
end LegendreTensor.Hodge
