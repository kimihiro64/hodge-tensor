/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import GeometricReduction
import OpenChains
import PeriodSpecialization

/-!
# Conjugation of actual cycle presentations

Conjugating the structure map preserves projectivity and the
codimensions of all points. Marking a chosen packet of cycles is
a separate question about relations among their periods.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open Module
namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) (s : AutoC) (p : Nat)

set_option maxHeartbeats 1600000 in
/-- Transport the closed immersion by changing the base isomorphism
on the first factor of the defining pullback. -/
instance conjProjective [pr : IsProjective X.hom] : IsProjective (conjX X s).hom := by
  let g := Spec.map s.symm.toCommRingCatIso.hom
  let S := Spec (CommRingCat.of Complex)
  have iso : IsIso g := by unfold g; infer_instance
  change IsProjective (CategoryStruct.comp X.hom g)
  refine pr.nonempty_presentation.elim (fun P => ?_)
  let N := Fin (P.ambientDimension + 1)
  let e : Quiver.Hom (ProjectiveSpace N S) (ProjectiveSpace N S) :=
    pullback.map _ _ _ _ g (CategoryStruct.id _) (CategoryStruct.id _)
      (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  have move : IsIso e := pullback.map_isIso _ _ _ _ g (CategoryStruct.id _)
    (CategoryStruct.id _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  have base : CategoryStruct.comp e (ProjectiveSpace.toBase N S) =
      CategoryStruct.comp (ProjectiveSpace.toBase N S) g := by
    unfold e ProjectiveSpace.toBase pullback.map
    exact pullback.lift_fst _ _ _
  have closed := P.isClosedImmersion
  refine IsProjective.mk (Nonempty.intro
    (ProjectiveSpace.Presentation.mk P.ambientDimension (CategoryStruct.comp P.immersion e) ?_))
  rw [Category.assoc, base, <- Category.assoc, P.immersion_toBase]

/-- The support points, their codimensions and all rational
coefficients can be retained without any comparison of cohomology. -/
def conjCycle (z : CycleSum X p) : CycleSum (conjX X s) p :=
  CycleSum.mk z.length z.point z.codim z.weight

def unconjCycle (z : CycleSum (conjX X s) p) : CycleSum X p :=
  CycleSum.mk z.length z.point z.codim z.weight

/-- Equivalence on the actual finite presentations, before quotienting
by any equivalence relation on cycles. -/
def conjCycleEquiv : Equiv (CycleSum X p) (CycleSum (conjX X s) p) where
  toFun := conjCycle X s p
  invFun := unconjCycle X s p
  left_inv _ := rfl
  right_inv _ := rfl

/-- A left inverse over the rationals suffices on rational classes.
No continuity of this linear splitting is asserted. -/
theorem twoMap_split :
    Exists fun q : HomQ (Two (AmbientClass X (2*p))) (AmbientClass X (2*p)) =>
      forall v, q (twoMap _ v) = v := by
  let a := Algebra.linearMap Rat (Padic 2)
  have ha : Function.Injective a := (algebraMap Rat (Padic 2)).injective
  refine Exists.elim (a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha))
    (fun g hg => ?_)
  let V := AmbientClass X (2*p)
  let r := (TensorProduct.lid Rat V).toLinearMap.comp
    (TensorProduct.map g (LinearMap.id : HomQ V V))
  refine Exists.intro r ?_
  intro v
  have one : g 1 = 1 := by
    have h := DFunLike.congr_fun hg 1
    change g (algebraMap Rat (Padic 2) 1) = 1 at h
    rwa [map_one] at h
  change TensorProduct.lid Rat V
    (TensorProduct.map g LinearMap.id (TensorProduct.tmul Rat (1 : Padic 2) v)) = v
  rw [TensorProduct.map_tmul, one, TensorProduct.lid_tmul, one_smul, LinearMap.id_apply]

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Evaluate a rational cohomology class on rational singular homology. -/
abbrev rationalPeriod :=
  (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap

theorem rationalPeriod_component (x : X.left) (hx : Order.coheight x = p) :
    rationalPeriod X p (cycleComponentSheafClass X x hx) = componentPeriod X p x hx := by
  change periodEquiv X (2*p) (cycleComponentSheafClass X x hx) = _
  unfold cycleComponentSheafClass componentPeriod
  exact periodEquiv_forget X (cycleComponentAnalyticClosedSupport X x) (2*p)
    (cycleComponentSupportedInjectiveClass X x hx)

set_option maxHeartbeats 1400000 in
/-- Pull back rational periods along an arbitrary map of cohomology.
The map on homology exists because the actual Betti spaces are finite. -/
theorem mark_of_class_map
    (R : HomQ (AmbientClass (conjX X s) (2*p)) (AmbientClass X (2*p))) :
    Exists fun m : HomQ (PeriodDomain X p) (PeriodDomain (conjX X s) p) =>
      forall v, (rationalPeriod (conjX X s) p v).comp m = rationalPeriod X p (R v) := by
  let U := PeriodDomain X p
  let W := PeriodDomain (conjX X s) p
  have finite : Module.Finite Rat W := period_homology_finite (conjX X s) (2*p)
  let D := LinearEquiv.ofBijective (rationalPeriod (conjX X s) p)
    (periodEquiv (conjX X s) (2*p)).bijective
  let B := D.symm.toLinearMap
  let L := (rationalPeriod X p).comp (R.comp B)
  let E := Module.evalEquiv Rat W
  let m := E.symm.toLinearMap.comp (L.dualMap.comp (Dual.eval Rat U))
  refine Exists.intro m ?_
  intro v
  apply LinearMap.ext
  intro x
  let y := rationalPeriod (conjX X s) p v
  have eq : E (m x) = L.dualMap (Dual.eval Rat U x) := E.apply_symm_apply _
  have val := DFunLike.congr_fun eq y
  change y (m x) = rationalPeriod X p (R (B y)) x at val
  have h : B y = v := D.symm_apply_apply v
  rw [h] at val
  exact val

/-- Two-adic comparison between the actual cohomology spaces. -/
abbrev twoComparison :=
  LinearEquiv (RingHom.id (Padic 2))
    (Two (AmbientClass X (2*p))) (Two (AmbientClass (conjX X s) (2*p)))

/-- The compatibility needed only on the chosen geometric generators. -/
def preservesComponents (A : twoComparison X s p) : Prop :=
  forall (x : X.left) (hx : Order.coheight x = p),
    twoMap _ (cycleComponentSheafClass (conjX X s) x hx) =
      A (twoMap _ (cycleComponentSheafClass X x hx))

set_option maxHeartbeats 1800000 in
/-- The marking is chosen before the homology class. It recovers
every rational class with the specified two-adic realization. -/
theorem exists_conj_mark (A : twoComparison X s p) :
    Exists fun m : HomQ (PeriodDomain X p) (PeriodDomain (conjX X s) p) =>
      forall (v : AmbientClass X (2*p)) (w : AmbientClass (conjX X s) (2*p)),
        twoMap _ w = A (twoMap _ v) ->
          (rationalPeriod (conjX X s) p w).comp m = rationalPeriod X p v := by
  refine Exists.elim (twoMap_split X p) (fun q hq => ?_)
  let a := A.symm.toLinearMap.restrictScalars Rat
  let R := q.comp (a.comp (twoMap (AmbientClass (conjX X s) (2*p))))
  refine Exists.elim (mark_of_class_map X s p R) (fun m hm => ?_)
  refine Exists.intro m ?_
  intro v w h
  have val : R w = v := by
    change q (A.symm (twoMap _ w)) = v
    rw [h, LinearEquiv.symm_apply_apply, hq]
  rw [hm, val]

/-- The rational period of a finite cycle presentation. -/
def sumPeriod (z : CycleSum X p) : Dual Rat (PeriodDomain X p) :=
  Finset.univ.sum fun i =>
    HSMul.hSMul (z.weight i) (componentPeriod X p (z.point i) (z.codim i))

theorem sumPeriod_apply (z : CycleSum X p) (b : PeriodDomain X p) :
    sumPeriod X p z b =
      Finset.univ.sum fun i => z.weight i * componentPeriod X p (z.point i) (z.codim i) b := by
  simp only [sumPeriod, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1200000 in
/-- The same homology map respects every actual finite presentation,
with its original rational weights and support points. -/
theorem conj_marks (A : twoComparison X s p) (compat : preservesComponents X s p A) :
    Exists fun m : HomQ (PeriodDomain X p) (PeriodDomain (conjX X s) p) =>
      (forall (v : AmbientClass X (2*p)) (w : AmbientClass (conjX X s) (2*p)),
        twoMap _ w = A (twoMap _ v) ->
          (rationalPeriod (conjX X s) p w).comp m = rationalPeriod X p v) /\
      (forall (x : X.left) (hx : Order.coheight x = p) (b : PeriodDomain X p),
        componentPeriod (conjX X s) p x hx (m b) = componentPeriod X p x hx b) /\
      forall z b, sumPeriod (conjX X s) p (conjCycleEquiv X s p z) (m b) =
        sumPeriod X p z b := by
  refine Exists.elim (exists_conj_mark X s p A) (fun m hm => ?_)
  have one (x : X.left) (hx : Order.coheight x = p) (b : PeriodDomain X p) :
      componentPeriod (conjX X s) p x hx (m b) = componentPeriod X p x hx b := by
    have orig := rationalPeriod_component X p x hx
    have dest := rationalPeriod_component (conjX X s) p x hx
    have eq := hm _ _ (compat x hx)
    let ev := fun f : Dual Rat (PeriodDomain X p) => f b
    let atImage := fun f : Dual Rat (PeriodDomain (conjX X s) p) => f (m b)
    exact (congrArg atImage dest).symm.trans ((congrArg ev eq).trans (congrArg ev orig))
  refine Exists.intro m (And.intro hm (And.intro one ?_))
  intro z b
  rw [sumPeriod_apply, sumPeriod_apply]
  change (Finset.univ.sum fun i => z.weight i *
    componentPeriod (conjX X s) p (z.point i) (z.codim i) (m b)) = _
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun t : Rat => z.weight i * t) (one (z.point i) (z.codim i) b)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1800000 in
/-- Descend a finite test at one conjugate. The same finite set of
points works over the original complex structure. -/
theorem algebraic_of_conjugate (A : twoComparison X s p) (compat : preservesComponents X s p A)
    (v : AmbientClass X (2*p)) (w : AmbientClass (conjX X s) (2*p))
    (hit : twoMap _ w = A (twoMap _ v))
    (alg : Membership.mem (algebraicCycleClassSpan (conjX X s) p) w) :
    Membership.mem (algebraicCycleClassSpan X p) v := by
  refine Exists.elim (conj_marks X s p A compat) (fun m hm => ?_)
  refine Exists.elim ((algebraic_iff_finite_period_test (conjX X s) p w).mp alg)
    (fun F hF => ?_)
  apply (algebraic_iff_finite_period_test X p v).mpr
  refine Exists.intro F ?_
  intro b hb
  have zero : rationalPeriod (conjX X s) p w (m b) = 0 := by
    apply hF
    intro i hi
    have z : componentPeriod X p i.val i.property b = 0 := hb i hi
    exact (hm.2.1 i.val i.property b).trans z
  let ev := fun f : Dual Rat (PeriodDomain X p) => f b
  exact (congrArg ev (hm.1 v w hit)).symm.trans zero

/-- For an absolute class the useful conjugate can depend on that
class. The normalized two-adic realization must agree for the class
and the cycle components under the same action. -/
def conjugateRecovery (P : GeometricInput X p) : Prop :=
  forall v, Membership.mem (hodgeClasses Rat X p) v ->
    (forall a, Exists fun w => Membership.mem (hodgeClasses Rat (conjX X a) p) w /\
      fieldToDeRhamCohomologyLinear Rat (conjX X a) (2*p) w =
        P.action.dr a (fieldToDeRhamCohomologyLinear Rat X (2*p) v) /\
      twoMap _ w = P.action.two a (twoMap _ v)) ->
    Exists fun a => preservesComponents X a p (P.action.two a) /\
      Exists fun w => twoMap _ w = P.action.two a (twoMap _ v) /\
        Membership.mem (algebraicCycleClassSpan (conjX X a) p) w

set_option maxHeartbeats 2000000 in
/-- Apply the absolute Hodge reduction and transport one algebraic
representative back. Both geometric hypotheses remain explicit. -/
theorem hodge_of_conjugate_recovery
    (P : forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
      (q : Nat), GeometricInput Y q)
    (supply : forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
      (q : Nat), conjugateRecovery Y q (P Y q)) :
    HodgeConjecture := by
  apply (full_reduction P).mpr
  intro Y _ _ _ q v hv absolute
  refine Exists.elim (supply Y q v hv absolute) (fun a ha => ?_)
  refine Exists.elim ha.2 (fun w hw => ?_)
  have alg := algebraic_of_conjugate Y a q ((P Y q).action.two a) ha.1 v w hw.1 hw.2
  exact Exists.intro 0 (Exists.intro (fun _ => 0)
    ((Submodule.mem_iff_dyadicApprox _ _ _).mp alg))

end
end LegendreTensor.Hodge
