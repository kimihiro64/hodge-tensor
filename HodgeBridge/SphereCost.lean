/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import SphereCut

/-!
# Supporting a whole Hodge class from a one-sphere comparison
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (D : Closeds X.left)
    (U V : Opens (TopCat.of (ComplexPoint X))) (t q : ContinuousMap V (ProbeSpace p))

variable (eps : Real) (fit : sphereFit X p U V t q eps)
    (levels : forall i, closedLevels X V (fun y => q y i))

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4500 in
include hp levels fit in
/-- The whole support costs one added level, independently of the
number of periods and the number of charts required for the base. -/
theorem sphere_support (depth : codimAtLeast X p D)
    (reach : outside X D <= Max.max V U) :
    Exists fun a : ProbeSpace p =>
      let Z := levelClosure X p V q a
      Norm.norm a < eps /\ codimAtLeast X p (Max.max D Z) /\
      forall v, transitionOnly p U V (onUnion X p U V v) ->
        Exists fun w : SupportedClass X (analyticSupport X (Max.max D Z)) (2*p) =>
          AlgebraicGeometry.ComplexPoint.forgetSupport Rat X
            (analyticSupport X (Max.max D Z)) (2*p) w = v := by
  refine Exists.elim (sphere_charges X p hp D U V t q eps fit levels
    (weaken_depth X hp depth) reach) fun a ha => Exists.intro a
      (And.intro ha.1 (And.intro (depth_union X depth ha.2.1) ?_))
  intro v quiet
  let Z := levelClosure X p V q a
  apply (periods_off_iff X p v _).mp
  intro y out
  have lift := outsideImage_anti X p
    (show D <= Max.max D Z from le_sup_left) out
  refine Exists.elim (LinearMap.mem_range.mp lift) fun u hu => ?_
  let d := openHomologyMap (2*p) reach u
  have eq : openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top) d = y :=
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) reach le_top) u).symm.trans hu
  by_contra nz
  have hit : Not (onUnion X p U V v d = 0) :=
    fun h => nz ((congrArg (rationalPeriod X p v) eq.symm).trans h)
  have blocked := (ha.2.2.2 _ quiet d hit).1
  rw [eq] at blocked
  exact blocked (outsideImage_anti X p le_sup_right out)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4500 in
include levels fit in
/-- The observer need not be assumed to lift on the union. In fact
the complement of each deep exclusion in the union fails to carry it.
One such exclusion supplies the scalar and the added level supplies
the remaining support. -/
theorem sphere_rank_drop (depth : codimAtLeast X p D)
    (reach : outside X D <= Max.max V U)
    (v : hodgeClasses Rat X p) (quiet : transitionOnly p U V (onUnion X p U V v.val))
    (x : PeriodDomain X p) (silent : silentObserver X p hp x)
    (unit : rationalPeriod X p v.val x = 1) :
    Membership.mem (algebraicCycleClassSpan X p) v.val /\
    Not (codimAtLeast X (p+1) D) /\
    (Exists fun z : X.left => Membership.mem (D : Set X.left) z /\
      Exists fun h : Order.coheight z = p => Not (componentPeriod X p z h x = 0)) /\
    scalarRepair X p x /\ patchSaving X p x /\
    missingRank X p + 1 <= Module.finrank Rat (LinearMap.range (silentPeriods X p hp)) := by
  refine Exists.elim (sphere_support X p hp D U V t q eps fit levels depth reach) fun a ha => ?_
  let Z := Max.max D (levelClosure X p V q a)
  have alg := algebraic_of_closed_support X p v.val
    (Exists.intro Z (And.intro ha.2.1 (ha.2.2 v.val quiet)))
  have take := excluded_component X p hp D U V t q eps fit levels depth reach
    v.val quiet x silent unit
  refine Exists.elim take.2 fun z hz => Exists.elim hz.2 fun h hit =>
    And.intro alg (And.intro take.1 (And.intro
      (Exists.intro z (And.intro hz.1 (Exists.intro h hit.1)))
      (And.intro hit.2.1 (And.intro hit.2.2 (silent_rank_drop X p hp v x silent unit alg)))))

/-- One comparison on a sphere, a uniform separation from zero, and
a proper exclusion. A lift is needed only for a shallow exclusion. -/
def sphereFor (v : AmbientClass X (2*p)) (x : PeriodDomain X p) : Prop :=
  Exists fun A : Closeds X.left => codimAtLeast X 1 A /\
  Exists fun L : Opens (TopCat.of (ComplexPoint X)) =>
  Exists fun M : Opens (TopCat.of (ComplexPoint X)) =>
    outside X A <= Max.max M L /\
    (codimAtLeast X p A \/ representedIn (2*p) (Max.max M L) Top.top x) /\
    transitionOnly p L M (onUnion X p L M v) /\
    Exists fun g : ContinuousMap M (ProbeSpace p) =>
    Exists fun f : ContinuousMap M (ProbeSpace p) =>
      (forall i, closedLevels X M (fun y => f y i)) /\
      Exists fun e => sphereFit X p L M g f e

theorem tubeFor.sphere (v : AmbientClass X (2*p)) (x : PeriodDomain X p)
    (data : tubeFor X p v x) : sphereFor X p v x := by
  refine Exists.elim data fun A ha => Exists.elim ha.2 fun L hl =>
    Exists.elim hl fun M hm => Exists.elim hm.2.2.2 fun g hg =>
    Exists.elim hg.2 fun f hf => Exists.elim hf.2 fun e he => ?_
  exact Exists.intro A (And.intro ha.1 (Exists.intro L (Exists.intro M
    (And.intro hm.1 (And.intro (Or.inr hm.2.1) (And.intro hm.2.2.1
      (Exists.intro g (Exists.intro f (And.intro (sectionTuple_levels X M p f hf.1)
        (Exists.intro e (sphereFit.of_slack X p L M g f e hg.1 he)))))))))))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
theorem sphereFor.saving (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (hx : silentObserver X p hp x) (one : rationalPeriod X p v.val x = 1)
    (data : sphereFor X p v.val x) :
    scalarRepair X p x /\ patchSaving X p x := by
  refine Exists.elim data fun A ha => Exists.elim ha.2 fun L hl =>
    Exists.elim hl fun M hm => Exists.elim hm.2.2.2 fun g hg =>
    Exists.elim hg fun f hf => Exists.elim hf.2 fun e he => ?_
  refine Or.elim hm.2.1 (fun deep => ?_) (fun lift => ?_)
  next =>
    have pay := sphere_rank_drop X p hp A L M g f e he hf.1 deep hm.1 v hm.2.2.1 x hx one
    exact And.intro pay.2.2.2.1 pay.2.2.2.2.1
  refine Exists.elim lift fun i hi => Exists.elim hi fun d hd => ?_
  refine Exists.elim (sphere_charges X p hp A L M g f e he hf.1 ha.1 hm.1) fun a h => ?_
  have nz : Not (onUnion X p L M v.val d = 0) := by
    intro zero
    exact one_ne_zero (one.symm.trans ((congrArg (rationalPeriod X p v.val) hd.symm).trans zero))
  have cut : chargedCut X p A x (levelClosure X p M f a) := by
    rw [<- hd]
    exact h.2.2.2 _ hm.2.2.1 d nz
  refine Exists.elim cut.2.2.2 fun z hz => Exists.elim hz.2.2 fun k hk => hk.2.2

theorem hodge_of_spheres (supply :
    forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
      (k : Nat) (hk : 0 < k), k < dim Y.left ->
      forall (d : Hypercohomology Y (reducedForms Y k) ((2*k : Nat) - (1 : Int)))
        (x : PeriodDomain Y k), silentObserver Y k hk x ->
        rationalPeriod Y k (reducedBetti Y k hk d) x = 1 ->
          sphereFor Y k (reducedBetti Y k hk d) x) :
    HodgeConjecture := by
  apply hodge_iff_silent.mpr
  intro Y _ _ _ k hk inside d x hx one
  let v : hodgeClasses Rat Y k := Subtype.mk (reducedBetti Y k hk d)
    ((reduced_image Y k hk _).mp (Exists.intro d rfl))
  exact (sphereFor.saving Y k hk v x hx one (supply Y k hk inside d x hx one)).2

end
end LegendreTensor.Hodge
