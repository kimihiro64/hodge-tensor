/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PeriodDetector
import PointPeriods
import RationalFiltration

/-!
# Recover all surviving periods from one complex number
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] (p : Nat)

theorem detector_zero_iff (f : FiltrationForm X p) (good : detectsFiltration X p f)
    (v : AmbientClass X (2*p)) :
    scalarPeriod X p f v = 0 <-> Membership.mem (hodgeClasses Rat X p) v := by
  rw [hodge_mem_iff_single]
  exact Iff.intro (good.2 v) (fun h => LinearMap.mem_ker.mp (good.1 h))

abbrev Decoder := LinearMap (RingHom.id Rat) Complex (AmbientClass X (2*p))

/-- One section of the measured image, extended to all complex scalars.
There is no continuity or height bound on this extension. -/
def sectionOnImage (f : FiltrationForm X p) (D : Decoder X p) : Prop :=
  forall v, scalarPeriod X p f (D (scalarPeriod X p f v)) = scalarPeriod X p f v

theorem section_exists (f : FiltrationForm X p) : Exists fun D => sectionOnImage X p f D := by
  let F := scalarPeriod X p f
  let W := LinearMap.range F
  let R := F.rangeRestrict
  have onto : Function.Surjective R := by
    intro y
    refine Exists.elim y.property fun x hx => Exists.intro x (Subtype.ext hx)
  refine Exists.elim (R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto))
    fun s hs => ?_
  have inj : Function.Injective W.subtype := Subtype.val_injective
  refine Exists.elim (W.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj))
    fun r hr => Exists.intro (s.comp r) ?_
  intro v
  have cut : r (F v) = R v := DFunLike.congr_fun hr (R v)
  change F (s (r (F v))) = F v
  rw [cut]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (R v))

theorem residual_hodge (f : FiltrationForm X p) (good : detectsFiltration X p f)
    (D : Decoder X p) (sec : sectionOnImage X p f D) (v : AmbientClass X (2*p)) :
    Membership.mem (hodgeClasses Rat X p) (v - D (scalarPeriod X p f v)) := by
  apply (detector_zero_iff X p f good _).mp
  rw [map_sub, sec v, sub_self]

variable [IsProjective X.hom]

/-- The same decoder must work for every period that has no strict
two-error saving. It may depend on the variety and the codimension. -/
def recoversPeriods (f : FiltrationForm X p) (D : Decoder X p) : Prop :=
  forall x, Not (patchSaving X p x) -> forall v,
    rationalPeriod X p (D (scalarPeriod X p f v)) x = rationalPeriod X p v x

/-- Any one of the sections works if Hodge holds. -/
theorem recovery_of_inclusion (h : hodgeClasses Rat X p <= algebraicCycleClassSpan X p)
    (f : FiltrationForm X p) (good : detectsFiltration X p f)
    (D : Decoder X p) (sec : sectionOnImage X p f D) : recoversPeriods X p f D := by
  intro x no v
  have lift : liftsEverywhere X p x := by
    by_contra miss
    exact no ((patchSaving_iff X p x).mpr miss)
  have alg := h (residual_hodge X p f good D sec v)
  have eq := (algebraic_iff_lift_tests X p _).mp alg x lift
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at eq
  exact eq.symm

theorem hodge_iff_scalar_recovery :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat), 0 < q -> Exists fun f => detectsFiltration Y q f /\
          Exists fun D => sectionOnImage Y q f D /\ recoversPeriods Y q f D := by
  constructor
  next =>
    intro h Y _ _ _ q _
    refine Exists.elim (detector_exists Y q) fun f hf =>
      Exists.elim (section_exists Y q f) fun D hd => ?_
    exact Exists.intro f (And.intro hf (Exists.intro D
      (And.intro hd (recovery_of_inclusion Y q (h Y q) f hf D hd))))
  next =>
    intro recover
    apply hodge_iff_point_descent.mpr
    intro Y _ _ _ q hq v s t hs ht r lt A z clean c read witness
    refine Exists.elim (recover Y q hq) fun f hf => Exists.elim hf.2 fun D hd => ?_
    refine Exists.elim witness fun x hx => Exists.intro x (And.intro hx ?_)
    by_contra no
    have zero := (detector_zero_iff Y q f hf.1 v).mpr (And.intro
      (Exists.intro s hs) (Exists.intro t ht))
    have eq := (hd.2 x no v).trans hx.1
    rw [zero, map_zero, map_zero, LinearMap.zero_apply] at eq
    exact zero_ne_one eq

/-- Rational rank of the one complex measurement. -/
def scalarRank (f : FiltrationForm X p) : Nat :=
  Module.finrank Rat (LinearMap.range (scalarPeriod X p f))

/-- Rational rank when also reporting the class modulo algebraic cycles. -/
def jointRank (f : FiltrationForm X p) : Nat :=
  Module.finrank Rat (LinearMap.range
    ((scalarPeriod X p f).prod (algebraicCycleClassSpan X p).mkQ))

omit [IsProjective X.hom] in
theorem detector_kernel (f : FiltrationForm X p) (good : detectsFiltration X p f) :
    LinearMap.ker (scalarPeriod X p f) = hodgeClasses Rat X p := by
  apply Submodule.ext
  intro v
  exact detector_zero_iff X p f good v

/-- Only the algebraic directions inside the Hodge subspace count. -/
def capturedHodge : Submodule Rat (AmbientClass X (2*p)) :=
  Min.min (hodgeClasses Rat X p) (algebraicCycleClassSpan X p)

private theorem rank_balance {s h j i n : Nat} (a : s+h = n) (b : j+i = n) :
    (j : Int) - s = (h : Int) - i := by omega

private theorem balance_le {s h j i : Nat} (e : (j : Int) - s = (h : Int) - i) :
    j <= s <-> h <= i := by omega

private theorem gap_aux {V : Type} [AddCommGroup V] [Module Rat V] [Module.Finite Rat V]
    (F : LinearMap (RingHom.id Rat) V Complex) (A H : Submodule Rat V)
    (ker : LinearMap.ker F = H) :
    (Module.finrank Rat (LinearMap.range (F.prod A.mkQ)) : Int) -
      Module.finrank Rat (LinearMap.range F) =
    (Module.finrank Rat H : Int) -
      Module.finrank Rat (show Submodule Rat V from Min.min H A) := by
  have a := LinearMap.finrank_range_add_finrank_ker F
  have b := LinearMap.finrank_range_add_finrank_ker (F.prod A.mkQ)
  rw [LinearMap.ker_prod, Submodule.ker_mkQ, ker] at b
  rw [ker] at a
  exact rank_balance a b

/-- Keep a signed difference. This requires no inclusion of the full
algebraic span in the Hodge subspace. -/
theorem detector_gap (f : FiltrationForm X p) (good : detectsFiltration X p f) :
    (jointRank X p f : Int) - scalarRank X p f =
      (Module.finrank Rat (hodgeClasses Rat X p) : Int) -
        Module.finrank Rat (capturedHodge X p) := by
  have dim := ambient_finite X p
  exact gap_aux (scalarPeriod X p f) (algebraicCycleClassSpan X p)
    (hodgeClasses Rat X p) (detector_kernel X p f good)

theorem rank_test_iff (f : FiltrationForm X p) (good : detectsFiltration X p f) :
    jointRank X p f <= scalarRank X p f <->
      hodgeClasses Rat X p <= algebraicCycleClassSpan X p := by
  have dim := ambient_finite X p
  rw [balance_le (detector_gap X p f good)]
  have le : capturedHodge X p <= hodgeClasses Rat X p := inf_le_left
  constructor
  next =>
    intro bound
    have eq := Submodule.eq_of_le_of_finrank_le le bound
    exact inf_eq_left.mp eq
  next =>
    intro incl
    have eq : capturedHodge X p = hodgeClasses Rat X p := inf_eq_left.mpr incl
    rw [eq]

/-- The rank comparison for one choice of form in each positive
codimension suffices. The corresponding recovery then works for all
observers, including the original witnesses of point descent. -/
theorem hodge_iff_joint_rank :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat), 0 < q -> Exists fun f => detectsFiltration Y q f /\
          jointRank Y q f <= scalarRank Y q f := by
  constructor
  next =>
    intro h Y _ _ _ q _
    refine Exists.elim (detector_exists Y q) fun f hf => Exists.intro f (And.intro hf ?_)
    exact (rank_test_iff Y q f hf).mpr (h Y q)
  next =>
    intro test
    apply hodge_iff_scalar_recovery.mpr
    intro Y _ _ _ q hq
    refine Exists.elim (test Y q hq) fun f hf => Exists.elim (section_exists Y q f)
      fun D hd => Exists.intro f (And.intro hf.1 (Exists.intro D (And.intro hd ?_)))
    exact recovery_of_inclusion Y q ((rank_test_iff Y q f hf.1).mp hf.2) f hf.1 D hd

end
end LegendreTensor.Hodge
