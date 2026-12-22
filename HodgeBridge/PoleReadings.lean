/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LocalExcision

/-!
# Finite measurements on a common shrinking overlap
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (A : Closeds X.left) (z : X.left)

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))
    (x : ComplexPoint X)

/-- A measurement takes its value at zero on all sufficiently
local boundaries after one algebraic deletion. Its codomain need
not have a linear or topological structure. -/
def blindAfter {M : Type} (f : OpenGroup (2*p-1) (Min.min V U) -> M) : Prop :=
  Exists fun P : Opens (TopCat.of (ComplexPoint X)) => genericPatch X z x P /\
    Exists fun le : P <= V =>
      forall D : Opens (TopCat.of (ComplexPoint X)), forall h : D <= P,
        forall y : OpenGroup (2*p-1) (Min.min D U),
          openHomologyMap (2*p-1) (show Min.min D U <= D from inf_le_left) y = 0 ->
          openHomologyMap (2*p-1) (show Min.min D U <= U from inf_le_right) y = 0 ->
          f (openHomologyMap (2*p-1) (inf_le_inf (h.trans le) le_rfl) y) = f 0

variable (hx : Membership.mem V x) {I : Type} {M : I -> Type}
    (F : forall i, OpenGroup (2*p-1) (Min.min V U) -> M i)
    (blind : forall i, blindAfter X p z U V x (F i))

set_option maxHeartbeats 1300000 in
include hx blind in
private theorem common_patch (s : Finset I) :
    Exists fun P : Opens (TopCat.of (ComplexPoint X)) => genericPatch X z x P /\
    Exists fun le : P <= V =>
      forall D : Opens (TopCat.of (ComplexPoint X)), forall h : D <= P,
        forall y : OpenGroup (2*p-1) (Min.min D U),
          openHomologyMap (2*p-1) (show Min.min D U <= D from inf_le_left) y = 0 ->
          openHomologyMap (2*p-1) (show Min.min D U <= U from inf_le_right) y = 0 ->
          forall i, Membership.mem s i ->
            F i (openHomologyMap (2*p-1) (inf_le_inf (h.trans le) le_rfl) y) = F i 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Exists.intro V (And.intro (genericPatch.neighborhood X z x hx)
      (Exists.intro le_rfl ?_))
    intro D h y a b i hi
    exact (Finset.notMem_empty i hi).elim
  | @insert i s hi ih =>
    refine Exists.elim ih fun P hp => Exists.elim hp.2 fun pv earlier =>
      Exists.elim (blind i) fun Q hq => Exists.elim hq.2 fun qv now =>
      Exists.intro (Min.min P Q) (And.intro (genericPatch.inter X z x hp.1 hq.1)
        (Exists.intro (inf_le_left.trans pv) ?_))
    intro D h y a b j hj
    rcases Finset.mem_insert.mp hj with e | old
    next =>
      subst j
      exact now D (h.trans inf_le_right) y a b
    next => exact earlier D (h.trans inf_le_left) y a b j old

variable [Fintype I] (b : PeriodDomain X p)
    (unit : rationalPeriod X p v b = 1) (joint : jointLift X p A z U x b)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4500 in
include hx blind joint in
/-- One matched lift of b is indistinguishable from zero on the
entire finite family, even after arbitrary rational rescaling. -/
theorem common_invisible :
    Exists fun w : OpenGroup (2*p-1) (Min.min V U) =>
      linkLift X p hp U V b w /\ forall r : Rat, forall i,
        F i (HSMul.hSMul r w) = F i 0 := by
  refine Exists.elim (common_patch X p z U V x hx F blind Finset.univ)
    fun P hpP => Exists.elim hpP.2 fun pv hit =>
    Exists.elim (joint P hpP.1) fun d hd => ?_
  let D := Min.min P (outside X A)
  let dv : D <= V := inf_le_left.trans pv
  let j := openHomologyMap (2*p-1) (inf_le_inf dv (le_refl U))
  refine Exists.elim (excise_link X p hp U V D dv d b hd) fun y hy =>
    Exists.intro (j y) (And.intro hy.2.2 ?_)
  intro r i
  rw [<- map_smul]
  exact hit D inf_le_left (HSMul.hSMul r y)
    (by rw [map_smul, hy.1, smul_zero]) (by rw [map_smul, hy.2.1, smul_zero])
    i (Finset.mem_univ i)

variable (T : Module.Dual Rat (OpenGroup (2*p-1) (Min.min V U)))
    (read : overlapReading p hp U V (onUnion X p U V v) T)

set_option maxHeartbeats 1700000 in
include hx blind joint unit read in
/-- One opposite pair defeats every decoder, including nonlinear
decoders with a constant term. The constant zero attains error one
on the pair. No bound on coefficients is used. -/
theorem link_collision :
    Exists fun w : OpenGroup (2*p-1) (Min.min V U) =>
      linkLift X p hp U V b w /\ T w = 1 /\ T (-w) = -1 /\
      (forall r : Rat, forall i, F i (HSMul.hSMul r w) = F i 0) /\
      forall decode : (forall i, M i) -> Complex,
        1 <= Norm.norm (decode (fun i => F i w) - (T w : Complex)) \/
        1 <= Norm.norm (decode (fun i => F i (-w)) - (T (-w) : Complex)) := by
  refine Exists.elim (common_invisible X p A z hp U V x hx F blind b joint) fun w hw => ?_
  have one := (read_link X p v hp U V T read b w hw.1).trans unit
  have neg : T (-w) = -1 := (map_neg T w).trans (congrArg Neg.neg one)
  refine Exists.intro w (And.intro hw.1 (And.intro one (And.intro neg (And.intro hw.2 ?_))))
  intro decode
  have posInputs : (fun i => F i w) = (fun i => F i 0) := by
    funext i
    simpa only [one_smul] using hw.2 1 i
  have negInputs : (fun i => F i (-w)) = (fun i => F i 0) := by
    funext i
    simpa only [neg_smul, one_smul] using hw.2 (-1) i
  rw [posInputs, negInputs, one, neg, Rat.cast_neg, Rat.cast_one]
  let c := decode (fun i => F i 0)
  rcases le_total c.re 0 with h | h
  next =>
    apply Or.inl
    refine le_trans ?_ (Complex.abs_re_le_norm (c-1))
    refine le_trans ?_ (neg_le_abs _)
    rw [Complex.sub_re, Complex.one_re, neg_sub]
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_right (neg_nonneg.mpr h)
  next =>
    apply Or.inr
    refine le_trans ?_ (Complex.abs_re_le_norm (c - -1))
    refine le_trans ?_ (le_abs_self _)
    rw [Complex.sub_re, Complex.neg_re, Complex.one_re, sub_neg_eq_add]
    exact le_add_of_nonneg_left h

end
end LegendreTensor.Hodge
