/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import UniformSupport

/-!
# Pulling back supported classes along flat maps
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable {X Y : CycleBase} (f : Quiver.Hom X Y)

/-- The set-theoretic inverse image of an algebraic support. -/
def inverseSupport (Z : Closeds Y.left) : Closeds X.left :=
  Closeds.mk (Set.preimage f.left (Z : Set Y.left)) (Z.isClosed.preimage f.left.continuous)

private theorem strictly_above [Flat f.left] (x : X.left) (y : Y.left) (h : f.left x < y) :
    Exists fun z : X.left => x < z /\ f.left z = y := by
  have g := Flat.generalizingMap f.left
  refine Exists.elim (g (Scheme.le_iff_specializes.mp h.le)) (fun z hz => ?_)
  refine Exists.intro z (And.intro ?_ hz.2)
  apply lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hz.1)
  intro e
  apply h.not_ge
  rw [<- hz.2]
  exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp e).map f.left.continuous)

private theorem coheight_bound [Flat f.left] (n : Nat) (x : X.left)
    (hx : Order.coheight x <= (n : ENat)) : Order.coheight (f.left x) <= (n : ENat) := by
  induction n generalizing x with
  | zero =>
    apply Order.coheight_le_coe_iff.mpr
    intro y hy
    refine Exists.elim (strictly_above f x y hy) (fun z hz => ?_)
    exact False.elim ((not_lt_of_ge (show (0 : ENat) <= Order.coheight z from bot_le))
      (Order.coheight_le_coe_iff.mp hx z hz.1))
  | succ n ih =>
    apply Order.coheight_le_coe_iff.mpr
    intro y hy
    refine Exists.elim (strictly_above f x y hy) (fun z hz => ?_)
    have low := Order.coheight_le_coe_iff.mp hx z hz.1
    rw [<- hz.2, Nat.cast_succ, ENat.lt_natCast_add_one_iff]
    rw [Nat.cast_succ, ENat.lt_natCast_add_one_iff] at low
    exact ih z low

/-- Flat pullback keeps all points above the required codimension. -/
theorem inverseSupport_codim [Flat f.left] (p : Nat) (Z : Closeds Y.left)
    (hZ : codimAtLeast Y p Z) : codimAtLeast X p (inverseSupport f Z) := by
  intro x hx
  by_cases e : Order.coheight x = Top.top
  next => rw [e]; exact le_top
  refine Exists.elim (ENat.ne_top_iff_exists.mp e) (fun n hn => ?_)
  exact (hZ (f.left x) hx).trans ((coheight_bound f n x hn.ge).trans hn.le)

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

private theorem outside_map (Z : Closeds Y.left)
    (x : ComplexPoint X) (hx : Membership.mem (outside X (inverseSupport f Z)) x) :
    Membership.mem (outside Y Z) (Point.map f x) := by
  refine And.intro trivial ?_
  change Not (Membership.mem (Z : Set Y.left) (Point.map f x).underlying)
  rw [Point.underlying_map]
  exact hx.2

private def onOpens (U : Opens (TopCat.of (ComplexPoint X)))
    (V : Opens (TopCat.of (ComplexPoint Y)))
    (h : forall x, Membership.mem U x -> Membership.mem V (Point.map f x)) :
    Quiver.Hom ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj U)
      ((Opens.toTopCat (TopCat.of (ComplexPoint Y))).obj V) :=
  TopCat.ofHom (ContinuousMap.mk
    (fun x : U => Subtype.mk (Point.map f x.val) (h x.val x.property))
    (((Point.continuous_map f).comp continuous_subtype_val).subtype_mk _))

/-- Singular pushforward on the ambient homology used in the period pairing. -/
def periodPush (p : Nat) :
    LinearMap (RingHom.id Rat) (PeriodDomain X p) (PeriodDomain Y p) :=
  homologyMap Rat (2*p) (onOpens f Top.top Top.top (fun _ _ => trivial))

/-- Cohomology pullback in the rational model of the statement. -/
def periodPull (p : Nat) :
    LinearMap (RingHom.id Rat) (AmbientClass Y (2*p)) (AmbientClass X (2*p)) :=
  (periodEquiv X (2*p)).symm.toAddMonoidHom.toRatLinearMap.comp
    ((periodPush f p).dualMap.comp (rationalPeriod Y p))

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1000000 in
theorem periodPull_apply (p : Nat) (v : AmbientClass Y (2*p)) (b : PeriodDomain X p) :
    rationalPeriod X p (periodPull f p v) b = rationalPeriod Y p v (periodPush f p b) := by
  let g := (periodPush f p).dualMap (rationalPeriod Y p v)
  let e := periodEquiv X (2*p)
  change e (e.symm g) b = g b
  rw [e.apply_symm_apply]

private theorem homology_square {A B C D : TopCat.{0}}
    (u : Quiver.Hom A B) (j : Quiver.Hom B D) (i : Quiver.Hom A C)
    (a : Quiver.Hom C D) (n : Nat)
    (comm : CategoryStruct.comp u j = CategoryStruct.comp i a)
    (d : Homology Rat A n) (b : Homology Rat C n) (h : homologyMap Rat n i d = b) :
    homologyMap Rat n j (homologyMap Rat n u d) = homologyMap Rat n a b := by
  have hmap := congrArg (homologyMap Rat n) comm
  rw [homologyMap_comp, homologyMap_comp] at hmap
  exact (DFunLike.congr_fun hmap d).trans (congrArg (homologyMap Rat n a) h)

private theorem push_outside (p : Nat) (Z : Closeds Y.left) (b : PeriodDomain X p)
    (hb : representedIn (2*p) (outside X (inverseSupport f Z)) Top.top b) :
    representedIn (2*p) (outside Y Z) Top.top (periodPush f p b) := by
  refine Exists.elim hb (fun h => fun h' => Exists.elim h' (fun d hd => ?_))
  let u := onOpens f (outside X (inverseSupport f Z)) (outside Y Z) (outside_map f Z)
  let a := onOpens f Top.top Top.top (fun _ _ => trivial)
  let i := (Opens.toTopCat (TopCat.of (ComplexPoint X))).map (homOfLE h)
  let k : outside Y Z <= Top.top := le_top
  let j := (Opens.toTopCat (TopCat.of (ComplexPoint Y))).map (homOfLE k)
  have comm : CategoryStruct.comp u j = CategoryStruct.comp i a := TopCat.ext (fun _ => rfl)
  refine Exists.intro k (Exists.intro (homologyMap Rat (2*p) u d) ?_)
  exact homology_square u j i a (2*p) comm d b hd

/-- The supported class pulls back to a class on the inverse image.
The inverse image can have the wrong codimension for a general map. -/
theorem supported_periodPull (p : Nat) (Z : Closeds Y.left) (v : AmbientClass Y (2*p))
    (hv : Exists fun c : SupportedClass Y (analyticSupport Y Z) (2*p) =>
      AlgebraicGeometry.ComplexPoint.forgetSupport Rat Y (analyticSupport Y Z) (2*p) c = v) :
    Exists fun c : SupportedClass X (analyticSupport X (inverseSupport f Z)) (2*p) =>
      AlgebraicGeometry.ComplexPoint.forgetSupport Rat X
        (analyticSupport X (inverseSupport f Z)) (2*p) c = periodPull f p v := by
  apply (supported_iff_off_periods X p (inverseSupport f Z) (periodPull f p v)).mpr
  intro b hb
  exact (periodPull_apply f p v b).trans
    ((supported_iff_off_periods Y p Z v).mp hv _ (push_outside f p Z b hb))

/-- Flat pullback preserves the rational cycle span in every degree. -/
theorem algebraic_periodPull [Flat f.left] (p : Nat) (v : AmbientClass Y (2*p))
    (hv : Membership.mem (algebraicCycleClassSpan Y p) v) :
    Membership.mem (algebraicCycleClassSpan X p) (periodPull f p v) := by
  refine Exists.elim ((algebraic_iff_closed_support Y p v).mp hv) (fun Z hZ => ?_)
  apply algebraic_of_closed_support
  exact Exists.intro (inverseSupport f Z) (And.intro (inverseSupport_codim f p Z hZ.1)
    (supported_periodPull f p Z v hZ.2))

set_option maxHeartbeats 900000 in
/-- The same test class can be pushed along every flat map. -/
theorem flat_push_lifts [Flat f.left] (p : Nat) (b : PeriodDomain X p)
    (lift : liftsEverywhere X p b) : liftsEverywhere Y p (periodPush f p b) := by
  intro y hy
  apply (componentPeriod_zero_iff Y p y hy _).mp
  apply cycle_period_zero Y p _ _ y hy
  intro c
  have alg := algebraic_periodPull f p c.val c.property
  exact (periodPull_apply f p c.val b).symm.trans
    ((algebraic_iff_lift_tests X p _).mp alg b lift)

/-- The tensor obstruction is transported by the singular pushforward
itself. The equality is only needed modulo the cycle span. -/
theorem flat_no_gain [Flat f.left] (p : Nat) (b : PeriodDomain X p)
    (lift : liftsEverywhere X p b) (v : AmbientClass X (2*p))
    (unit : rationalPeriod X p v b = 1) (w : AmbientClass Y (2*p))
    (hit : Membership.mem (algebraicCycleClassSpan X p) (periodPull f p w - v)) :
    let c := periodPush f p b
    rationalPeriod Y p w c = 1 /\ avoidsClosed Y p c /\
      forall K : Submodule Rat (PeriodDomain Y p), (Membership.mem K c \/
        (forall k : K, rationalPeriod Y p w k.val = 0)) ->
        Not (contractionGap (algebraicCycleClassSpan Y p) (rationalPeriod Y p) K c w) := by
  have e := (algebraic_iff_lift_tests X p _).mp hit b lift
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, unit, periodPull_apply] at e
  have out := flat_push_lifts f p b lift
  exact And.intro e (And.intro (avoidsClosed_of_lifts Y p _ out)
    (no_gain_of_lifts Y p _ out w e))

end
end LegendreTensor.Hodge
