/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import SliceRank

/-!
# A support from a compressed family of section evaluations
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
    (quiet : forall x, onUnion X p U V v
      (openHomologyMap (2*p) (show U <= Max.max V U from le_sup_right) x) = 0)
    (t : ContinuousMap V Complex) (w : ContinuousMap V Real)
    (move : ContinuousMap (Prod V Complex) V) (r : Real) (collar : diskCollar U V t w move r)
    (mark : forall y : V, w y = 0 ->
      Membership.mem (pointClosed X z : Set X.left) (Point.underlying (X := X) y.val))
    (O : X.left.Opens) (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)
    (a : Complex) (small : Norm.norm a < r) {n : Nat} (s : Fin n -> LocalSection X O)

def markedLevel : Set V := {y | w y = 0 /\ t y = a}

set_option maxHeartbeats 1900000 in
omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
include hz mark inside in
/-- One lost linear coordinate cuts the current stratum. Only the
chosen interior level must lie in the zero set. Other zeros are allowed. -/
theorem level_equation
    (less : Module.finrank Complex (rowSpan X O V s (markedLevel X V t w a)) <
      Module.finrank Complex (rowSpan X O V s {y | w y = 0})) :
    Exists fun f : LocalSection X O => Exists fun D : Closeds X.left =>
      (forall y : V, w y = 0 ->
        (Membership.mem (D : Set X.left) (Point.underlying (X := X) y.val) <->
          Point.evaluate O f y.val = 0)) /\
      D <= pointClosed X z /\ codimAtLeast X (k+1) D /\
      markedCut X V w (t - ContinuousMap.const V a) <= D := by
  let S := markedLevel X V t w a
  let T := {y : V | w y = 0}
  refine Exists.elim (row_equation X O V inside s S T (fun _ h => h.1) less)
    fun f hf => Exists.elim (section_levels X O V inside f 0) fun C hc => ?_
  let D := Min.min (pointClosed X z) C
  have trace (y : V) (hy : w y = 0) :
      Membership.mem (D : Set X.left) (Point.underlying (X := X) y.val) <->
        Point.evaluate O f y.val = 0 :=
    Iff.intro (fun e => (hc y).mp e.2) (fun e => And.intro (mark y hy) ((hc y).mpr e))
  have sub : D <= pointClosed X z := inf_le_left
  have avoid : Not (Membership.mem (D : Set X.left) z) := by
    intro bad
    have all : pointClosed X z <= D :=
      closure_minimal (Set.singleton_subset_iff.mpr bad) D.isClosed
    exact Exists.elim hf.2 fun y hy => hy.2 ((trace y hy.1).mp (all (mark y hy.1)))
  refine Exists.intro f (Exists.intro D (And.intro trace (And.intro sub (And.intro ?_ ?_))))
  next =>
    intro y hy
    have mem : Membership.mem (closure ({z} : Set X.left)) y := sub hy
    have h : y < z := by
      refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
        (specializes_iff_mem_closure.mpr mem)) ?_
      intro le
      have same := (Scheme.le_iff_specializes.mp le).antisymm
        (specializes_iff_mem_closure.mpr mem)
      apply avoid
      have e : z = y := same.eq.symm
      rw [e]
      exact hy
    rw [Nat.cast_add, Nat.cast_one, <- hz]
    exact Order.coheight_add_one_le h
  next =>
    apply closure_minimal _ D.isClosed
    intro b hb
    refine Exists.elim hb fun y hy => ?_
    rw [<- hy.2]
    exact (trace y hy.1.1).mpr
      (hf.1 y (And.intro hy.1.1 (sub_eq_zero.mp (show t y - a = 0 from hy.1.2))))

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4800 in
include hp hz unit reach quiet collar mark inside small in
/-- A shared linear decoder of strictly smaller dimension suffices
on one interior level. No boundary approximation is required. -/
theorem level_drop (m : Nat) (code : rowCode X O V s (markedLevel X V t w a) m)
    (cheap : m < Module.finrank Complex (rowSpan X O V s {y | w y = 0})) :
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
  have both := moving_patch p U V t w move r collar (onUnion X p U V v) quiet
  have fit : circleFit V t w r (t - ContinuousMap.const V a) := by
    intro y _ _
    change Norm.norm (t y - a - t y) < r
    rw [sub_right_comm, sub_self, zero_sub, norm_neg]
    exact small
  have less := lt_of_le_of_lt (row_price X O V s _ m code) cheap
  refine Exists.elim (level_equation X k z hz V t w mark O inside a s less)
    fun f hf => Exists.elim hf fun D hd => ?_
  have sub := hd.2.1
  have depth := hd.2.2.1
  have old := marked_vanish X U V t w move r (t - ContinuousMap.const V a)
    collar fit p hp A reach v both
  have zero : vanishesOff X p v (Max.max A D) :=
    fun b hb => old b (outsideImage_anti X p (sup_le_sup le_rfl hd.2.2.2) hb)
  let x := patchPush X p A u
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

end
end LegendreTensor.Hodge
