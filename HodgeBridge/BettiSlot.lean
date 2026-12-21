/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import OpenChains

/-!
# The separating pair on rational Betti homology

A scalar, a singular homology class and a cohomology class form
one slot. The period pairing tests the two occupied summands
against each other.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular PiTensorProduct TensorInsertion Module
namespace LegendreTensor.Hodge
noncomputable section

section Test

variable {V B : Type} [AddCommGroup V] [Module Rat V] [AddCommGroup B] [Module Rat B]
    (H C : Submodule Rat V) (L : LinearMap (RingHom.id Rat) V (Dual Rat B))

/-- Homology classes which evaluate to zero on every member of T. -/
def bettiKernel (T : Submodule Rat H) : Submodule Rat B :=
  (T.map (L.comp H.subtype)).dualCoannihilator

theorem mem_bettiKernel (T : Submodule Rat H) (b : B) :
    Membership.mem (bettiKernel H L T) b <->
      forall x : H, Membership.mem T x -> L x.val b = 0 := by
  rw [bettiKernel, Submodule.mem_dualCoannihilator]
  constructor
  next =>
    intro zero x hx
    exact zero _ (Submodule.mem_map.mpr (Exists.intro x (And.intro hx rfl)))
  next =>
    intro zero f hf
    refine Exists.elim (Submodule.mem_map.mp hf) (fun x hx => ?_)
    rw [<- hx.2]
    exact zero x hx.1

/-- Use the two coordinate axes of the simultaneous test separately. -/
theorem answer_axes (u : Dual Rat H) (h : H) (b : B)
    (answer : answersPeriods H C L u h Set.univ b) :
    (forall x : H, L x.val b = u x) /\ (forall c : C, L c.val b = 0) := by
  constructor
  next =>
    intro x
    have e := answer.2 (x, 0) (Set.mem_univ _)
    change L (x.val + 0) b = u x at e
    rwa [add_zero] at e
  next =>
    intro c
    have e := answer.2 (0, c) (Set.mem_univ _)
    change L (0 + c.val) b = u 0 at e
    rwa [zero_add, map_zero] at e

/-- The branch occurs in actual homology for the same b and h. -/
theorem answer_branch (T : Submodule Rat H) (u : Dual Rat H) (h : H) (b : B)
    (answer : answersPeriods H C L u h Set.univ b)
    (branch : T <= LinearMap.ker u \/ (forall x : T.dualAnnihilator, x.val h = 0)) :
    Membership.mem (bettiKernel H L T) b \/
      (forall y : bettiKernel H L T, L h.val y.val = 0) := by
  cases branch with
  | inl hu =>
    left
    apply (mem_bettiKernel H L T b).mpr
    intro x hx
    exact ((answer_axes H C L u h b answer).1 x).trans (LinearMap.mem_ker.mp (hu hx))
  | inr ht =>
    right
    intro y
    let f := (Dual.eval Rat B y.val).comp (L.comp H.subtype)
    have hf : Membership.mem T.dualAnnihilator f :=
      (Submodule.mem_dualAnnihilator _).mpr ((mem_bettiKernel H L T y.val).mp y.property)
    exact ht (Subtype.mk f hf)

/-- Place complementary homology and cohomology summands beside the unit. -/
abbrev BettiSlot (B V : Type) := Prod (Prod Rat B) V

/-- The period pairing on opposite summands and multiplication on the line. -/
def bettiPair : LinearMap (RingHom.id Rat) (BettiSlot B V) (Dual Rat (BettiSlot B V)) :=
  let a := (LinearMap.fst Rat Rat B).comp (LinearMap.fst Rat (Prod Rat B) V)
  let x := (LinearMap.snd Rat Rat B).comp (LinearMap.fst Rat (Prod Rat B) V)
  let c := L.comp (LinearMap.snd Rat (Prod Rat B) V)
  let e := x.dualMap.comp c
  a.smulRight a + e + e.flip

theorem bettiPair_apply (z w : BettiSlot B V) :
    bettiPair L z w = z.1.1 * w.1.1 + L z.2 w.1.2 + L w.2 z.1.2 := rfl

theorem bettiPair_injective (iso : Function.Bijective L) :
    Function.Injective (bettiPair L) := by
  intro z w h
  have eq (y : BettiSlot B V) := DFunLike.congr_fun h y
  apply Prod.ext
  next =>
    apply Prod.ext
    next =>
      have e := eq ((1, 0), 0)
      simpa only [bettiPair_apply, mul_one, map_zero, LinearMap.zero_apply, add_zero] using e
    next =>
      by_contra ne
      have out : Not (Membership.mem (Bot.bot : Submodule Rat B) (z.1.2 - w.1.2)) :=
        fun hx => ne (sub_eq_zero.mp ((Submodule.mem_bot Rat).mp hx))
      refine Exists.elim (Submodule.exists_le_ker_of_notMem out) (fun f hf => ?_)
      refine Exists.elim (iso.2 f) (fun v hv => ?_)
      have e := eq ((0, 0), v)
      apply hf.1
      rw [map_sub, sub_eq_zero]
      simpa only [bettiPair_apply, mul_zero, map_zero, zero_add, hv] using e
  next =>
    apply iso.1
    apply LinearMap.ext
    intro x
    have e := eq ((0, x), 0)
    simpa only [bettiPair_apply, mul_zero, map_zero, LinearMap.zero_apply, zero_add,
      add_zero] using e

/-- All cohomology entries are cycle classes. The homology entry
annihilates the test space in the given degree. -/
def bettiPart (T : Submodule Rat H) : Submodule Rat (BettiSlot B V) :=
  ((Top.top : Submodule Rat Rat).prod (bettiKernel H L T)).prod C

def bettiSign (B V : Type) [AddCommGroup B] [Module Rat B] [AddCommGroup V] [Module Rat V] :
    Module.End Rat (BettiSlot B V) :=
  ((-LinearMap.fst Rat Rat B).prod (LinearMap.snd Rat Rat B)).prodMap 1

def bettiInsert (V : Type) [AddCommGroup V] [Module Rat V] (b : B) :
    Module.End Rat (BettiSlot B V) :=
  ((0 : Dual Rat (Prod Rat B)).prod ((LinearMap.fst Rat Rat B).smulRight b)).prodMap 0

def bettiRemove (v : V) : Module.End Rat (BettiSlot B V) :=
  (((L v).comp (LinearMap.snd Rat Rat B)).prod (0 : LinearMap (RingHom.id Rat)
    (Prod Rat B) B)).prodMap 0

theorem betti_actions (T : Submodule Rat H) (u : Dual Rat H) (h : H) (b : B)
    (answer : answersPeriods H C L u h Set.univ b)
    (branch : T <= LinearMap.ker u \/ (forall x : T.dualAnnihilator, x.val h = 0)) :
    let A := bettiPart H C L T
    let d := bettiInsert V b
    let q := bettiRemove L h.val
    (forall (z : BettiSlot B V) (a : A), bettiPair L (d z) a.val = 0) /\
      ((forall z, Membership.mem A (d z)) \/ (forall a : A, q a.val = 0)) := by
  intro A d q
  constructor
  next =>
    intro z a
    have ha : Membership.mem C a.val.2 := a.property.2
    have kill : L a.val.2 b = 0 :=
      (answer_axes H C L u h b answer).2 (Subtype.mk a.val.2 ha)
    rw [bettiPair_apply]
    change (0 : Rat) * a.val.1.1 + L 0 a.val.1.2 +
      L a.val.2 (HSMul.hSMul z.1.1 b) = 0
    rw [zero_mul, map_zero, LinearMap.zero_apply, map_smul, kill, smul_zero, zero_add, zero_add]
  next =>
    cases answer_branch H C L T u h b answer branch with
    | inl stable =>
      left
      intro z
      exact And.intro (And.intro trivial
        ((bettiKernel H L T).smul_mem z.1.1 stable)) C.zero_mem
    | inr zero =>
      right
      intro a
      change ((L h.val a.val.1.2, (0 : B)), (0 : V)) = 0
      rw [zero (Subtype.mk a.val.1.2 a.property.1.2)]
      rfl

/-- The two active directions and the sign on the actual Betti slot. -/
theorem betti_rules (b : B) (v : V) (unit : L v b = 1) :
    let S := bettiSign B V
    let d := bettiInsert V b
    let q := bettiRemove L v
    let P := d * q + q * d
    S * S = 1 /\ d * d = 0 /\ q * q = 0 /\
    S * d = -(d * S) /\ S * q = -(q * S) /\
    (forall z : BettiSlot B V, P z = ((z.1.1, HSMul.hSMul (L v z.1.2) b), 0)) /\
    P * P = P := by
  intro S d q P
  have proj (z : BettiSlot B V) :
      P z = ((z.1.1, HSMul.hSMul (L v z.1.2) b), 0) := by
    change (((0 : Rat) + L v (HSMul.hSMul z.1.1 b),
      HSMul.hSMul (L v z.1.2) b + (0 : B)), (0 : V) + 0) = _
    rw [map_smul, unit, smul_eq_mul, mul_one, zero_add, add_zero, add_zero]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro proj ?_)))))
  next =>
    apply LinearMap.ext
    intro z
    change ((- -z.1.1, z.1.2), z.2) = z
    rw [neg_neg]
  next =>
    apply LinearMap.ext
    intro z
    change (((0 : Rat), HSMul.hSMul (0 : Rat) b), (0 : V)) = 0
    rw [zero_smul]
    rfl
  next =>
    apply LinearMap.ext
    intro z
    change ((L v 0, (0 : B)), (0 : V)) = 0
    rw [map_zero]
    rfl
  next =>
    apply LinearMap.ext
    intro z
    change ((-(0 : Rat), HSMul.hSMul z.1.1 b), (0 : V)) =
      ((-(0 : Rat), -HSMul.hSMul (-z.1.1) b), -(0 : V))
    rw [neg_smul, neg_neg, neg_zero, neg_zero]
  next =>
    apply LinearMap.ext
    intro z
    change ((-(L v z.1.2), (0 : B)), (0 : V)) =
      ((-(L v z.1.2), -(0 : B)), -(0 : V))
    rw [neg_zero, neg_zero]
  next =>
    apply LinearMap.ext
    intro z
    rw [Module.End.mul_apply, proj, proj]
    simp [unit]

/-- Orthogonality and the branch are proved on the actual subspace.
For powers the required comparison maps and geometric conditions
are spelled out in the last clause. -/
def bettiBound (T : Submodule Rat H) (b : B) (h : H) : Prop :=
  let S := bettiSign B V
  let d := bettiInsert V b
  let q := bettiRemove L h.val
  let P := d * q + q * d
  let A := bettiPart H C L T
  Function.Injective (bettiPair L) /\
  (forall z : BettiSlot B V, P z = ((z.1.1, HSMul.hSMul (L h.val z.1.2) b), 0)) /\
  (forall (z : BettiSlot B V) (a : A), bettiPair L (d z) a.val = 0) /\
  ((forall z, Membership.mem A (d z)) \/ (forall a : A, q a.val = 0)) /\
  2 * pairingRank A (bettiPair L) <= finrank Rat (BettiSlot B V) + finrank Rat P.ker /\
  forall (n : Nat) (W : Type) [AddCommGroup W] [Module Rat W] [Module.Finite Rat W]
    (A : Submodule Rat W) (pair : LinearMap (RingHom.id Rat) W (Module.Dual Rat W)),
    Function.Injective pair ->
    forall (F G : Fin n -> Module.End Rat W)
      (e : LinearMap (RingHom.id Rat) W
        (PiTensorProduct Rat (fun _ : Fin n => BettiSlot B V))),
    Function.Injective e ->
    (forall i x, e (F i x) = signedMap S d i (e x)) ->
    (forall i x, e (G i x) = signedMap S q i (e x)) ->
    (forall i (a b : A), pair (F i a) b = 0) ->
    ((forall i (a : A), Membership.mem A (F i a)) \/
      (forall i (a b : A), pair (G i a) b = 0)) ->
    2 * pairingRank A pair <= finrank Rat W +
      finrank Rat (LinearMap.range ((patternMap P Bot.bot).comp e))

theorem bettiBound_of_answer [Module.Finite Rat B] (iso : Function.Bijective L)
    (T : Submodule Rat H) (u : Dual Rat H) (h : H) (b : B)
    (answer : answersPeriods H C L u h Set.univ b)
    (branch : T <= LinearMap.ker u \/ (forall x : T.dualAnnihilator, x.val h = 0)) :
    bettiBound H C L T b h := by
  have fin : Module.Finite Rat V := Module.Finite.of_injective L iso.1
  have sep := bettiPair_injective L iso
  have acts := betti_actions H C L T u h b answer branch
  have r := betti_rules L b h.val answer.1
  refine And.intro sep (And.intro r.2.2.2.2.2.1 (And.intro acts.1
    (And.intro acts.2 (And.intro ?_ ?_))))
  next =>
    refine paired_alternative _ _ sep (bettiInsert V b) (bettiRemove L h.val)
      (fun a c => acts.1 a.val c) ?_ r.2.1 r.2.2.1
    cases acts.2 with
    | inl stable => exact Or.inl (fun a => stable a.val)
    | inr zero =>
      right
      intro a c
      rw [zero a, map_zero, LinearMap.zero_apply]
  next =>
    intro n W _ _ _ A pair inj
    exact signedMap_bound A pair inj (bettiSign B V) (bettiInsert V b) (bettiRemove L h.val)
      r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.2

end Test

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The Betti group in which the normalized test takes place. -/
abbrev bettiSpace (p : Nat) := Homology Rat (supportPair X Top.top).fst (2*p)

set_option maxHeartbeats 1500000 in
theorem cycle_period_zero (p : Nat) (b : bettiSpace X p)
    (kill : forall c : algebraicCycleClassSpan X p,
      (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap c.val b = 0)
    (x : X.left) (hx : Order.coheight x = p) :
    componentPeriod X p x hx b = 0 := by
  have mem : Membership.mem (algebraicCycleClassSpan X p) (cycleComponentSheafClass X x hx) := by
    unfold algebraicCycleClassSpan
    refine (le_sSup (a := Submodule.span Rat {cycleComponentSheafClass X x hx}) ?_) ?_
    next => exact Exists.intro x (Exists.intro hx rfl)
    next => exact Submodule.subset_span (Set.mem_singleton _)
  have z := kill (Subtype.mk _ mem)
  change periodEquiv X (2*p) (cycleComponentSheafClass X x hx) b = 0 at z
  unfold cycleComponentSheafClass at z
  rw [periodEquiv_forget] at z
  exact z

/-- One and the same normalized pair tests every actual component
and supplies the operators in bettiBound. -/
def bettiObstruction (p : Nat) (T : Submodule Rat (hodgeClasses Rat X p)) : Prop :=
  Exists fun b : bettiSpace X p =>
  Exists fun h : hodgeClasses Rat X p =>
    periodEquiv X (2*p) h.val b = 1 /\
    (forall x hx, componentPeriod X p x hx b = 0) /\
    bettiBound (hodgeClasses Rat X p) (algebraicCycleClassSpan X p)
      (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap T b h

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 2048 in
/-- The space and degree are fixed before the test subspace is chosen. -/
theorem not_hodge_forces_betti (failure : Not HodgeConjecture) :
    Exists fun Y : CycleBase =>
    Exists fun integral : IsIntegral Y.left =>
    Exists fun smooth : Smooth Y.hom =>
    Exists fun projective : IsProjective Y.hom =>
    Exists fun p : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      forall T : Submodule Rat (hodgeClasses Rat Y p), bettiObstruction Y p T := by
  refine Exists.elim (not_hodge_forces_global_periods failure) (fun Y hY => ?_)
  refine Exists.elim hY (fun integral hi => ?_)
  refine Exists.elim hi (fun smooth hs => ?_)
  refine Exists.elim hs (fun projective hp => ?_)
  refine Exists.elim hp (fun p hw => ?_)
  refine Exists.intro Y (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro p ?_))))
  intro T
  refine Exists.elim (hw T) (fun u hu => ?_)
  refine Exists.elim hu (fun h hh => ?_)
  refine Exists.elim hh.2.2.2.2 (fun b answer => ?_)
  let L := (periodEquiv Y (2*p)).toAddMonoidHom.toRatLinearMap
  have iso : Function.Bijective L := (periodEquiv Y (2*p)).bijective
  have dim : Module.Finite Rat (Homology Rat (supportPair Y Top.top).fst (2*p)) :=
    period_homology_finite Y (2*p)
  let H := hodgeClasses Rat Y p
  let C := algebraicCycleClassSpan Y p
  have axes := answer_axes H C L u h b answer
  have zero := cycle_period_zero Y p b axes.2
  have bound := bettiBound_of_answer H C L iso T u h b answer hh.2.2.1
  exact Exists.intro b (Exists.intro h (And.intro answer.1 (And.intro zero bound)))

set_option maxHeartbeats 1400000 in
/-- The full rational Hodge statement as a test on single rational
homology classes. No prior choice of components is required. -/
theorem hodge_iff_component_periods :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (p : Nat) (b : bettiSpace Y p), (forall x hx, componentPeriod Y p x hx b = 0) ->
        forall h : hodgeClasses Rat Y p, periodEquiv Y (2*p) h.val b = 0 := by
  constructor
  next =>
    intro hc Y _ _ _ p b zero h
    have mem : Membership.mem (algebraicCycleClassSpan Y p) h.val := hc Y p h.property
    refine Exists.elim ((algebraic_iff_finite_period_test Y p h.val).mp mem) (fun s hs => ?_)
    exact hs b (fun i _ => zero i.val i.property)
  next =>
    intro recover
    by_contra failure
    refine Exists.elim (not_hodge_forces_betti failure) (fun Y hY => ?_)
    refine Exists.elim hY (fun integral hi => ?_)
    refine Exists.elim hi (fun smooth hs => ?_)
    refine Exists.elim hs (fun projective hp => ?_)
    refine Exists.elim hp (fun p hw => ?_)
    refine Exists.elim (hw Bot.bot) (fun b hb => ?_)
    refine Exists.elim hb (fun h hh => ?_)
    exact one_ne_zero (hh.1.symm.trans (recover Y p b hh.2.1 h))

end
end LegendreTensor.Hodge
