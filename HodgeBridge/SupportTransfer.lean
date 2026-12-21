/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import SupportDescent

/-!
# Transport of homology tests through open restrictions

The pullback on scalar extensions need not be invertible. The source
and target degrees are independent.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular Module

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

/-- Every rational functional on cohomology comes from a rational
homology class, with respect to the actual period map. -/
theorem realize_period_test (f : Dual Rat (AmbientClass X (2*p))) :
    Exists fun b : PeriodDomain X p => forall v, rationalPeriod X p v b = f v := by
  let W := PeriodDomain X p
  have finite : Module.Finite Rat W := period_homology_finite X (2*p)
  let D := LinearEquiv.ofBijective (rationalPeriod X p) (periodEquiv X (2*p)).bijective
  refine Exists.elim ((Module.evalEquiv Rat W).surjective (f.comp D.symm.toLinearMap))
    (fun c hc => ?_)
  refine Exists.intro c ?_
  intro w
  have t := DFunLike.congr_fun hc (D w)
  change rationalPeriod X p w c = f (D.symm (D w)) at t
  rw [LinearEquiv.symm_apply_apply] at t
  exact t

set_option maxRecDepth 3000 in
set_option maxHeartbeats 560000 in
/-- A homology test annihilating the scalar-extended restriction
kernel also kills the corresponding component. -/
theorem offComponent_of_test (x : X.left) (hx : Order.coheight x = p)
    (b : PeriodDomain X p) (f : HomQ (Two (AmbientClass X (2*p))) Rat)
    (ev : forall v, rationalPeriod X p v b = f (twoMap _ v))
    (kill : forall u, LinearMap.baseChange (Padic 2) (complementPeriods X p x) u = 0 ->
      f u = 0) : offComponent X p x b := by
  apply (componentPeriod_zero_iff X p x hx b).mp
  let w := cycleComponentSheafClass X x hx
  let atB := fun t : Dual Rat (PeriodDomain X p) => t b
  refine (congrArg atB (rationalPeriod_component X p x hx)).symm.trans ((ev w).trans ?_)
  apply kill
  have on_kernel {M N : Type} [AddCommGroup M] [Module Rat M] [AddCommGroup N] [Module Rat N]
      (G : HomQ M N) (t : M) (ht : G t = 0) :
      LinearMap.baseChange (Padic 2) G (twoMap M t) = 0 := by
    change LinearMap.baseChange (Padic 2) G (TensorProduct.tmul Rat (1 : Padic 2) t) = 0
    rw [LinearMap.baseChange_tmul, ht, TensorProduct.tmul_zero]
  exact on_kernel (complementPeriods X p x) (cycleComponentSheafClass X x hx)
    (complementPeriods_component X p x hx)

variable (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (q : Nat)

/-- A rational-linear pullback on two-adic classes. -/
abbrev supportPullback := HomQ (Two (AmbientClass Y (2*q))) (Two (AmbientClass X (2*p)))

/-- Pullback carries each kernel of restriction on the target into
some kernel on the source. -/
def respectsSupport (T : supportPullback X p Y q) : Prop :=
  forall y : Y.left, Order.coheight y = q ->
    Exists fun x : X.left => Order.coheight x = p /\
      forall u, LinearMap.baseChange (Padic 2) (complementPeriods Y q y) u = 0 ->
        LinearMap.baseChange (Padic 2) (complementPeriods X p x) (T u) = 0

set_option maxHeartbeats 450000 in
/-- Pull back a single scalar-valued test. The same rational splitting
serves every matching pair, before the choice of a component. -/
theorem transport_lift_test (T : supportPullback X p Y q) (res : respectsSupport X p Y q T)
    (b : PeriodDomain X p) (lift : liftsEverywhere X p b) :
    Exists fun c : PeriodDomain Y q => liftsEverywhere Y q c /\
      forall (v : AmbientClass X (2*p)) (w : AmbientClass Y (2*q)),
        T (twoMap _ w) = twoMap _ v -> rationalPeriod Y q w c = rationalPeriod X p v b := by
  let a := Algebra.linearMap Rat (Padic 2)
  have ha : Function.Injective a := (algebraMap Rat (Padic 2)).injective
  refine Exists.elim (a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha))
    (fun g hg => ?_)
  let r := g.comp (TensorProduct.rid Rat (Padic 2)).toLinearMap
  have r_one (t : Rat) : r (twoMap Rat t) = t := by
    change g (TensorProduct.rid Rat (Padic 2) (TensorProduct.tmul Rat (1 : Padic 2) t)) = t
    rw [TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
    exact DFunLike.congr_fun hg t
  let f := r.comp (((periodAtTwo X p b).restrictScalars Rat).comp T)
  refine Exists.elim (realize_period_test Y q (f.comp (twoMap _))) (fun c hc => ?_)
  refine Exists.intro c (And.intro ?_ ?_)
  next =>
    intro y hy
    refine offComponent_of_test Y q y hy c f hc ?_
    intro u hu
    refine Exists.elim (res y hy) (fun x hx => ?_)
    exact (congrArg r (periodAtTwo_zero X p x b (lift x hx.1) _ (hx.2 u hu))).trans (map_zero r)
  next =>
    intro v w hit
    refine (hc w).trans ?_
    change r (periodAtTwo X p b (T (twoMap _ w))) = rationalPeriod X p v b
    exact (congrArg r ((congrArg (periodAtTwo X p b) hit).trans
      (periodAtTwo_apply X p b v))).trans (r_one _)

/-- Descent uses no equality between chosen normal generators. -/
theorem algebraic_of_supportPullback (T : supportPullback X p Y q)
    (res : respectsSupport X p Y q T)
    (v : AmbientClass X (2*p)) (w : AmbientClass Y (2*q))
    (hit : T (twoMap _ w) = twoMap _ v)
    (alg : Membership.mem (algebraicCycleClassSpan Y q) w) :
    Membership.mem (algebraicCycleClassSpan X p) v := by
  apply (algebraic_iff_lift_tests X p v).mpr
  intro b lift
  refine Exists.elim (transport_lift_test X p Y q T res b lift) (fun c hc => ?_)
  exact (hc.2 v w hit).symm.trans ((algebraic_iff_lift_tests Y q w).mp alg c hc.1)

/-- A morphism on the duals of the open complements can be chosen
separately on each component. All squares use the same ambient map. -/
def restrictionSquares (T : supportPullback X p Y q) : Prop :=
  forall y : Y.left, Order.coheight y = q ->
    Exists fun x : X.left => Order.coheight x = p /\
      Exists fun R : HomQ
        (Two (Dual Rat (Homology Rat (supportPair Y
          (cycleComponentAnalyticClosedSupport Y y)).snd (2*q))))
        (Two (Dual Rat (Homology Rat (supportPair X
          (cycleComponentAnalyticClosedSupport X x)).snd (2*p)))) =>
        forall u,
          LinearMap.baseChange (Padic 2) (complementPeriods X p x) (T u) =
            R (LinearMap.baseChange (Padic 2) (complementPeriods Y q y) u)

theorem respectsSupport_of_squares (T : supportPullback X p Y q)
    (square : restrictionSquares X p Y q T) : respectsSupport X p Y q T := by
  intro y hy
  refine Exists.elim (square y hy) (fun x hx => ?_)
  refine Exists.elim hx.2 (fun R hR => ?_)
  refine Exists.intro x (And.intro hx.1 ?_)
  intro u hu
  exact (hR u).trans ((congrArg R hu).trans (map_zero R))

/-- A failure of algebraicity persists through all matching rational
images of the same support comparison, with one common observer. -/
theorem transport_obstruction (T : supportPullback X p Y q) (res : respectsSupport X p Y q T)
    (b : PeriodDomain X p) (lift : liftsEverywhere X p b)
    (v : AmbientClass X (2*p)) (norm : rationalPeriod X p v b = 1) :
    Exists fun c : PeriodDomain Y q => liftsEverywhere Y q c /\
      forall w : AmbientClass Y (2*q), T (twoMap _ w) = twoMap _ v ->
        rationalPeriod Y q w c = 1 /\ Not (Membership.mem (algebraicCycleClassSpan Y q) w) /\
        forall K : Submodule Rat (PeriodDomain Y q),
          (Membership.mem K c \/ (forall k : K, rationalPeriod Y q w k.val = 0)) ->
            Not (contractionGap (algebraicCycleClassSpan Y q) (rationalPeriod Y q) K c w) := by
  refine Exists.elim (transport_lift_test X p Y q T res b lift) (fun c hc => ?_)
  refine Exists.intro c (And.intro hc.1 ?_)
  intro w hit
  have hw := (hc.2 v w hit).trans norm
  refine And.intro hw (And.intro ?_ (no_gain_of_lifts Y q c hc.1 w hw))
  intro alg
  have h := algebraic_of_supportPullback X p Y q T res v w hit alg
  exact one_ne_zero (norm.symm.trans ((algebraic_iff_lift_tests X p v).mp h b lift))

/-- For a field conjugate use the inverse of the prescribed comparison
on cohomology. Open restrictions need only commute in this direction. -/
theorem algebraic_of_conjugate_squares (s : AutoC) (A : twoComparison X s p)
    (squares : restrictionSquares X p (conjX X s) p (A.symm.toLinearMap.restrictScalars Rat))
    (v : AmbientClass X (2*p)) (w : AmbientClass (conjX X s) (2*p))
    (hit : twoMap _ w = A (twoMap _ v))
    (alg : Membership.mem (algebraicCycleClassSpan (conjX X s) p) w) :
    Membership.mem (algebraicCycleClassSpan X p) v := by
  let T : supportPullback X p (conjX X s) p := A.symm.toLinearMap.restrictScalars Rat
  have eq : T (twoMap _ w) = twoMap _ v :=
    (congrArg A.symm hit).trans (A.symm_apply_apply _)
  exact algebraic_of_supportPullback X p (conjX X s) p T
    (respectsSupport_of_squares X p (conjX X s) p T squares) v w eq alg

set_option maxHeartbeats 700000 in
/-- Failure would supply one fixed pair before any choice of the
other variety, codimension, pullback, target class, or rank test. -/
theorem not_hodge_forces_transport (failure : Not HodgeConjecture) :
    Exists fun U : CycleBase =>
    Exists fun integral : IsIntegral U.left =>
    Exists fun smooth : Smooth U.hom =>
    Exists fun projective : IsProjective U.hom =>
    Exists fun r : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      Exists fun v : hodgeClasses Rat U r =>
      Exists fun b : PeriodDomain U r =>
        rationalPeriod U r v.val b = 1 /\ liftsEverywhere U r b /\
        forall (Z : CycleBase) [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
            (t : Nat) (T : supportPullback U r Z t), respectsSupport U r Z t T ->
          Exists fun c : PeriodDomain Z t => liftsEverywhere Z t c /\
            forall w : AmbientClass Z (2*t), T (twoMap _ w) = twoMap _ v.val ->
              rationalPeriod Z t w c = 1 /\ Not (Membership.mem (algebraicCycleClassSpan Z t) w) /\
              forall K : Submodule Rat (PeriodDomain Z t),
                (Membership.mem K c \/ (forall k : K, rationalPeriod Z t w k.val = 0)) ->
                  Not (contractionGap (algebraicCycleClassSpan Z t)
                    (rationalPeriod Z t) K c w) := by
  refine Exists.elim (not_hodge_forces_betti failure) (fun U hU => ?_)
  refine Exists.elim hU (fun integral hi => ?_)
  refine Exists.elim hi (fun smooth hs => ?_)
  refine Exists.elim hs (fun projective hp => ?_)
  refine Exists.elim hp (fun r hw => ?_)
  refine Exists.elim (hw Bot.bot) (fun b hb => ?_)
  refine Exists.elim hb (fun v hv => ?_)
  have lift : liftsEverywhere U r b := fun x hx =>
    (componentPeriod_zero_iff U r x hx b).mp (hv.2.1 x hx)
  refine Exists.intro U (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro r (Exists.intro v
      (Exists.intro b (And.intro hv.1 (And.intro lift ?_))))))))
  intro Z _ _ _ t T res
  exact transport_obstruction U r Z t T res b lift v.val hv.1

end
end LegendreTensor.Hodge
