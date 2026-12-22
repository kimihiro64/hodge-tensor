/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import OpenRefinement

/-!
# Local period corrections and their common obstruction

Test a rational class on the first open against one chosen homology
lift. Require the correcting class to vanish after a further exclusion.
The second open can depend on the correction. A single ambient observer
controls all these choices.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

/-- Rational cohomology on the actual analytic complement. -/
abbrev PatchClass (A : Closeds X.left) :=
  Cohomology Rat (TopCat.of (outside X A)) (2*p)

def patchPairing (A : Closeds X.left) (v : PatchClass X p A) :
    Module.Dual Rat (PatchCycles X p A) :=
  cohomologyEquivDualHomology Rat (TopCat.of (outside X A)) (2*p) v

def patchRestriction {A B : Closeds X.left} (le : A <= B) :
    LinearMap (RingHom.id Rat) (PatchClass X p A) (PatchClass X p B) :=
  cohomologyMap Rat (2*p)
    ((Opens.toTopCat (TopCat.of (ComplexPoint X))).map (homOfLE (outside_le X le)))

theorem patchPairing_refine {A B : Closeds X.left} (le : A <= B)
    (v : PatchClass X p A) (u : PatchCycles X p B) :
    patchPairing X p B (patchRestriction X p le v) u =
      patchPairing X p A v (refinePush X p le u) :=
  cohomologyEquivDualHomology_cohomologyMap Rat (2*p) _ v u

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3600 in
/-- Every local class lost under a further exclusion comes from a
global class supported on that very exclusion. No extension of the
initial class to the projective variety is assumed. -/
theorem supported_extension {A B : Closeds X.left} (le : A <= B)
    (hb : codimAtLeast X p B) (v : PatchClass X p A)
    (zero : patchRestriction X p le v = 0) :
    Exists fun w : algebraicCycleClassSpan X p =>
      (Exists fun z : SupportedClass X (analyticSupport X B) (2*p) =>
        AlgebraicGeometry.ComplexPoint.forgetSupport Rat X (analyticSupport X B)
          (2*p) z = w.val) /\
      forall u : PatchCycles X p A,
        patchPairing X p A v u = rationalPeriod X p w.val (patchPush X p A u) := by
  have vanish (u : PatchCycles X p B) :
      patchPairing X p A v (refinePush X p le u) = 0 := by
    rw [<- patchPairing_refine, zero]
    unfold patchPairing
    rw [map_zero]
    rfl
  let f := patchPush X p A
  have inRange : Membership.mem (LinearMap.range f.dualMap) (patchPairing X p A v) := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro u hu
    have mem : Membership.mem (outsideImage X p B) (patchPush X p A u) := by
      rw [show patchPush X p A u = 0 from LinearMap.mem_ker.mp hu]
      exact (outsideImage X p B).zero_mem
    have r := (refine_iff_image X p A B hb u).mpr mem
    rw [sup_eq_right.mpr le] at r
    refine Exists.elim r.choose_spec fun z hz => ?_
    rw [<- hz]
    exact vanish z
  refine Exists.elim inRange fun g hg => ?_
  refine Exists.elim ((periodEquiv X (2*p)).surjective g) fun w hw => ?_
  have agree (u : PatchCycles X p A) :
      patchPairing X p A v u = rationalPeriod X p w (patchPush X p A u) := by
    change patchPairing X p A v u = periodEquiv X (2*p) w (f u)
    rw [hw]
    exact (DFunLike.congr_fun hg u).symm
  have support := (supported_iff_off_periods X p B w).mpr (by
    intro b rep
    refine Exists.elim rep.choose_spec fun u hu => ?_
    change patchPush X p B u = b at hu
    rw [<- hu, <- patchPush_refine X p le, <- agree, vanish])
  have alg := algebraic_of_closed_support X p w
    (Exists.intro B (And.intro hb support))
  exact Exists.intro (Subtype.mk w alg) (And.intro support agree)

/-- Each scalar may choose its own lift and its own two supports. -/
def localReading (x : PeriodDomain X p) (a : Rat) : Prop :=
  Exists fun A : Closeds X.left => Exists fun B : Closeds X.left =>
  Exists fun le : A <= B => Exists fun u : PatchCycles X p A =>
  Exists fun v : PatchClass X p A =>
    codimAtLeast X p B /\ patchPush X p A u = x /\ patchRestriction X p le v = 0 /\
      patchPairing X p A v u = a

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 3600 in
/-- Taking the local class on an open and varying the representative
does not enlarge the space of answers. -/
theorem localReading_iff (x : PeriodDomain X p) (a : Rat) :
    localReading X p x a <->
      Exists fun w : algebraicCycleClassSpan X p => rationalPeriod X p w.val x = a := by
  constructor
  next =>
    intro h
    refine Exists.elim h fun A ha => Exists.elim ha fun B hb => Exists.elim hb fun le hl =>
      Exists.elim hl fun u hu => Exists.elim hu fun v hv => ?_
    refine Exists.elim (supported_extension X p le hv.1 v hv.2.2.1) fun w hw =>
      Exists.intro w ?_
    rw [<- hv.2.1, <- hw.2, hv.2.2.2]
  next =>
    intro h
    refine Exists.elim h fun w hw => ?_
    refine Exists.elim ((algebraic_iff_closed_support X p w.val).mp w.property) fun B hb => ?_
    let A := (Bot.bot : Closeds X.left)
    have lift : representedIn (2*p) (outside X A) Top.top x := by
      have eq : outside X A = Top.top := by
        ext z
        change (True /\ Not False) <-> True
        simp
      rw [eq]
      exact representedIn_self _ _ x
    refine Exists.elim lift.choose_spec fun u hu => ?_
    let D := cohomologyEquivDualHomology Rat (TopCat.of (outside X A)) (2*p)
    let v := D.symm ((rationalPeriod X p w.val).comp (patchPush X p A))
    have pairing (y : PatchCycles X p A) : patchPairing X p A v y =
        rationalPeriod X p w.val (patchPush X p A y) :=
      DFunLike.congr_fun (D.apply_symm_apply _) y
    let le : A <= B := bot_le
    refine Exists.intro A (Exists.intro B (Exists.intro le
      (Exists.intro u (Exists.intro v (And.intro hb.1 (And.intro hu (And.intro ?_ ?_)))))))
    next =>
      apply (cohomologyEquivDualHomology Rat _ _).injective
      rw [map_zero]
      apply LinearMap.ext
      intro z
      change patchPairing X p B (patchRestriction X p le v) z = 0
      exact (patchPairing_refine X p le v z).trans ((pairing _).trans
        ((congrArg (rationalPeriod X p w.val) (patchPush_refine X p le z)).trans
          ((supported_iff_off_periods X p B w.val).mp hb.2 _
            (Exists.intro le_top (Exists.intro z rfl)))))
    next =>
      change patchPush X p A u = x at hu
      rw [pairing, hu, hw]

end
end LegendreTensor.Hodge
