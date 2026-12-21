/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Homology.LiftObstruction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Lifting closed subschemes across a principal first-order thickening

For cyclic modules the full lifting obstruction is detected by the class
of the parameter in the conormal module. The test can be made on fibers
when the conormal module is projective.
-/

set_option autoImplicit false
noncomputable section
universe u
open Module

namespace Ideal

variable {A : Type u} [CommRing A] (I : Ideal A)

private theorem linear_criterion (x : I) :
    HasFirstOrderLift x.val (HasQuotient.Quotient A I) <->
      Exists fun d : LinearMap (RingHom.id A) I (HasQuotient.Quotient A I) => d x = 1 := by
  let B := HasQuotient.Quotient A I
  let p := Algebra.linearMap A B
  have surj : Function.Surjective p := Ideal.Quotient.mk_surjective
  have eq (a : A) : p a = 0 <-> Membership.mem I a := Ideal.Quotient.eq_zero_iff_mem
  have kill (b : B) : HSMul.hSMul x.val b = 0 := by
    have hx : algebraMap A B x.val = 0 := (eq _).mpr x.property
    rw [Algebra.smul_def, hx, zero_mul]
  rw [Module.hasFirstOrderLift_iff p kill surj]
  constructor
  next =>
    intro h
    refine Exists.elim h (fun d hd => ?_)
    let f : LinearMap (RingHom.id A) I (LinearMap.ker p) :=
      I.subtype.codRestrict _ (fun a => (eq _).mpr a.property)
    refine Exists.intro (d.comp f) ?_
    have same : f x = Module.relationInclusion p x.val kill 1 := by
      apply Subtype.ext
      change x.val = x.val * 1
      rw [mul_one]
    rw [LinearMap.comp_apply, same, <- LinearMap.comp_apply, hd]
    exact map_one (algebraMap A B)
  next =>
    intro h
    refine Exists.elim h (fun d hd => ?_)
    let f : LinearMap (RingHom.id A) (LinearMap.ker p) I :=
      (LinearMap.ker p).subtype.codRestrict _ (fun a => (eq _).mp a.property)
    refine Exists.intro (d.comp f) ?_
    apply LinearMap.ext
    intro a
    have same : f (Module.relationInclusion p x.val kill a) = HSMul.hSMul a x := by
      apply Subtype.ext
      exact mul_comm x.val a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, same, map_smul, hd,
      Algebra.smul_def, mul_one]
    rfl

/-- A linear functional must take value one on the parameter class. -/
theorem lift_iff_conormal (x : I) :
    HasFirstOrderLift x.val (HasQuotient.Quotient A I) <->
      Exists fun f : Dual (HasQuotient.Quotient A I) I.Cotangent =>
        f (I.toCotangent x) = 1 := by
  rw [I.linear_criterion x]
  constructor
  next =>
    intro h
    refine Exists.elim h (fun d hd => ?_)
    have zero (a b : I) : d (a * b) = 0 := by
      have ha : algebraMap A (HasQuotient.Quotient A I) a.val = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr a.property
      change d (HSMul.hSMul a.val b) = 0
      rw [map_smul, Algebra.smul_def, ha, zero_mul]
    have surj : Function.Surjective (algebraMap A (HasQuotient.Quotient A I)) :=
      Ideal.Quotient.mk_surjective
    refine Exists.intro
      (LinearMap.extendScalarsOfSurjective surj (Ideal.Cotangent.lift d zero)) ?_
    rw [LinearMap.extendScalarsOfSurjective_apply, Ideal.Cotangent.lift_toCotangent, hd]
  next =>
    intro h
    refine Exists.elim h (fun f hf => ?_)
    exact Exists.intro ((f.restrictScalars A).comp I.toCotangent) hf

/-- A lifted defining ideal has reduction I and colon ideal I at t. -/
def IsIdealLift (t : A) (J : Ideal A) : Prop :=
  J + Ideal.span ({t} : Set A) = I /\
  forall a : A, Membership.mem J (t * a) <-> Membership.mem I a

private theorem sum_mem_iff (J : Ideal A) (t a : A) :
    Membership.mem (J + Ideal.span ({t} : Set A)) a <->
      Exists fun b => Membership.mem J (t * b - a) := by
  rw [Ideal.add_eq_sup, Submodule.mem_sup]
  constructor
  next =>
    intro h
    refine Exists.elim h (fun u hu => Exists.elim hu.2 (fun v hv => ?_))
    refine Exists.elim (Ideal.mem_span_singleton.mp hv.1) (fun b hb => ?_)
    refine Exists.intro b ?_
    rw [<- hb, <- hv.2, add_comm u v, sub_add_eq_sub_sub, sub_self, zero_sub]
    exact J.neg_mem hu.1
  next =>
    intro h
    refine Exists.elim h (fun b hb => ?_)
    refine Exists.intro (a - t * b) (And.intro ?_ (Exists.intro (t * b) (And.intro ?_ ?_)))
    next => rw [<- neg_sub]; exact J.neg_mem hb
    next => exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    next => exact sub_add_cancel _ _

/-- A module lift produces a lifted defining ideal. No generator or
algebra structure on the lifted module is supplied in advance. -/
theorem lift_iff_ideal (t : A) :
    HasFirstOrderLift t (HasQuotient.Quotient A I) <-> Exists (I.IsIdealLift t) := by
  constructor
  next =>
    intro h
    refine Exists.elim h (fun V hv => Exists.elim hv (fun a hw =>
      Exists.elim hw (fun m he => Exists.elim he (fun q hq => ?_))))
    refine Exists.elim (hq.1 1) (fun v hv => ?_)
    let f : LinearMap (RingHom.id A) A V := LinearMap.toSpanSingleton A V v
    let J : Ideal A := LinearMap.ker f
    have eq (b : A) : q (f b) = Ideal.Quotient.mk I b := by
      change q (HSMul.hSMul b v) = _
      rw [map_smul, hv, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
    have eqmul (b c : A) : Membership.mem J (t * b - c) <-> HSMul.hSMul t (f b) = f c := by
      change f (t * b - c) = 0 <-> _
      rw [map_sub, sub_eq_zero]
      exact Iff.of_eq (congrArg (fun z => z = f c) (map_smul f t b))
    refine Exists.intro J (And.intro ?_ ?_)
    next =>
      apply SetLike.ext
      intro c
      rw [sum_mem_iff, <- Ideal.Quotient.eq_zero_iff_mem, <- eq, hq.2.2]
      constructor
      next =>
        intro h
        refine Exists.elim h (fun b hb => ?_)
        exact Exists.intro (f b) ((eqmul b c).mp hb)
      next =>
        intro h
        refine Exists.elim h (fun x hx => ?_)
        refine Exists.elim (Ideal.Quotient.mk_surjective (q x)) (fun b hb => ?_)
        refine Exists.intro b ((eqmul b c).mpr ?_)
        have z : q (f b - x) = 0 := by rw [map_sub, eq, hb, sub_self]
        rw [hq.2.1, smul_sub, sub_eq_zero] at z
        exact z.trans hx
    next =>
      intro b
      rw [<- Ideal.Quotient.eq_zero_iff_mem (I := I), <- eq, hq.2.1]
      change f (HSMul.hSMul t b) = 0 <-> _
      rw [map_smul]
  next =>
    intro h
    refine Exists.elim h (fun J hJ => ?_)
    have le : J <= I := by
      intro x hx
      exact (hJ.2 x).mp (J.mul_mem_left t hx)
    let q := J.liftQ (Algebra.linearMap A (HasQuotient.Quotient A I))
      (show J <= LinearMap.ker (Algebra.linearMap A (HasQuotient.Quotient A I)) from
        fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (le hx))
    have eq (x : A) : q (J.mkQ x) = 0 <-> Membership.mem I x :=
      Ideal.Quotient.eq_zero_iff_mem
    refine Exists.intro (HasQuotient.Quotient A J)
      (Exists.intro inferInstance (Exists.intro inferInstance
        (Exists.intro q (And.intro ?_ (And.intro ?_ ?_)))))
    next =>
      intro v
      refine Exists.elim (Ideal.Quotient.mk_surjective v) (fun a ha => ?_)
      exact Exists.intro (J.mkQ a) ha
    next =>
      intro v
      refine Exists.elim (J.mkQ_surjective v) (fun a ha => ?_)
      rw [<- ha, eq, <- map_smul, <- LinearMap.mem_ker, Submodule.ker_mkQ]
      exact (hJ.2 a).symm
    next =>
      intro v
      refine Exists.elim (J.mkQ_surjective v) (fun a ha => ?_)
      rw [<- ha, eq, <- hJ.1, sum_mem_iff]
      have e (b : A) : HSMul.hSMul t (J.mkQ b) = J.mkQ a <->
          Membership.mem J (t * b - a) := by
        rw [<- map_smul, <- sub_eq_zero, <- map_sub, <- LinearMap.mem_ker, Submodule.ker_mkQ]
        rfl
      constructor
      next =>
        intro h
        refine Exists.elim h (fun b hb => ?_)
        exact Exists.intro (J.mkQ b) ((e b).mpr hb)
      next =>
        intro h
        refine Exists.elim h (fun v hv => ?_)
        refine Exists.elim (J.mkQ_surjective v) (fun b hb => ?_)
        exact Exists.intro b ((e b).mp (by rw [hb, hv]))

end Ideal

namespace Module

variable {B : Type u} [CommRing B] {V : Type*} [AddCommGroup V] [Module B V]

/-- Check the entire image of evaluation at every maximal ideal. -/
theorem dual_value_one_iff (B : Type u) [CommRing B] {V : Type*}
    [AddCommGroup V] [Module B V] (x : V) :
    (Exists fun f : Dual B V => f x = 1) <->
      forall J : Ideal B, J.IsMaximal -> Exists fun f : Dual B V =>
        Not (Membership.mem J (f x)) := by
  constructor
  next =>
    intro h J hJ
    refine Exists.elim h (fun f hf => Exists.intro f ?_)
    rw [hf]
    exact fun h => hJ.ne_top ((Ideal.eq_top_iff_one J).mpr h)
  next =>
    intro h
    let I : Ideal B := LinearMap.range (Dual.eval B V x)
    have full : I = Top.top := by
      by_contra proper
      refine Exists.elim (Ideal.exists_le_maximal I proper) (fun J hJ => ?_)
      refine Exists.elim (h J hJ.1) (fun f hf => ?_)
      exact hf (hJ.2 (Exists.intro f rfl))
    exact (Ideal.eq_top_iff_one I).mp full

/-- For projective modules the fiber alone detects a unimodular element.
The argument also covers projectives of infinite rank. -/
theorem Projective.dual_value_one_iff (x : V) [Projective B V] :
    (Exists fun f : Dual B V => f x = 1) <->
      forall J : Ideal B, J.IsMaximal ->
        Not (Membership.mem (HSMul.hSMul J (Top.top : Submodule B V)) x) := by
  rw [Module.dual_value_one_iff]
  constructor
  next =>
    intro h J hJ hx
    refine Exists.elim (h J hJ) (fun f hf => ?_)
    apply hf
    refine Submodule.smul_induction_on (p := fun v => Membership.mem J (f v)) hx ?_ ?_
    next =>
      intro r hr v _
      rw [map_smul]
      exact J.mul_mem_right _ hr
    next =>
      intro v w hv hw
      rw [map_add]
      exact J.add_mem hv hw
  next =>
    intro h J hJ
    by_contra fail
    apply h J hJ
    refine Exists.elim (Module.projective_def.mp (inferInstance : Projective B V))
      (fun s hs => ?_)
    have values (f : Dual B V) : Membership.mem J (f x) := by
      by_contra n
      exact fail (Exists.intro f n)
    have eq := hs x
    rw [Finsupp.linearCombination_apply] at eq
    refine Eq.mp (congrArg (fun y => Membership.mem
      (HSMul.hSMul J (Top.top : Submodule B V)) y) eq) ?_
    apply Submodule.sum_mem
    intro v _
    exact Submodule.smul_mem_smul (values ((Finsupp.lapply v).comp s)) (Submodule.mem_top)
end Module

namespace Ideal

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- Necessary and sufficient for a lifted defining ideal, with the
linear functionals taken on the conormal module. -/
theorem exists_lift_iff_dual (x : I) :
    Exists (I.IsIdealLift x.val) <->
      Exists fun f : Dual (HasQuotient.Quotient A I) I.Cotangent =>
        f (I.toCotangent x) = 1 := by
  rw [<- I.lift_iff_ideal, I.lift_iff_conormal]

/-- The local tests use global functionals, with a possibly different
functional at each point. Projectivity is not needed. -/
theorem exists_lift_iff_readings (x : I) :
    Exists (I.IsIdealLift x.val) <->
      forall J : Ideal (HasQuotient.Quotient A I), J.IsMaximal ->
        Exists fun f : Dual (HasQuotient.Quotient A I) I.Cotangent =>
          Not (Membership.mem J (f (I.toCotangent x))) := by
  rw [I.exists_lift_iff_dual, Module.dual_value_one_iff]

/-- Projectivity allows us to use just the class in each closed fiber. -/
theorem exists_lift_iff_fibers (x : I)
    [Module.Projective (HasQuotient.Quotient A I) I.Cotangent] :
    Exists (I.IsIdealLift x.val) <->
      forall J : Ideal (HasQuotient.Quotient A I), J.IsMaximal ->
        Not (Membership.mem (HSMul.hSMul J
          (Top.top : Submodule (HasQuotient.Quotient A I) I.Cotangent)) (I.toCotangent x)) := by
  rw [I.exists_lift_iff_dual, Module.Projective.dual_value_one_iff]

/-- At a closed point precisely the parameters outside the square
of its ideal permit a lift. -/
theorem exists_lift_maximal_iff [I.IsMaximal] (x : I) :
    Exists (I.IsIdealLift x.val) <-> Not (Membership.mem (I ^ 2) x.val) := by
  let := Ideal.Quotient.field I
  rw [I.exists_lift_iff_dual, <- I.toCotangent_eq_zero x]
  constructor
  next =>
    intro h z
    refine Exists.elim h (fun f hf => ?_)
    rw [z, map_zero] at hf
    exact zero_ne_one hf
  next =>
    exact Module.Projective.exists_dual_eq_one (HasQuotient.Quotient A I)

end Ideal

namespace Module.PrincipalThickening

open CategoryTheory CategoryTheory.Abelian ModuleCat

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (T : PrincipalThickening A R) (I : Ideal A) (ht : Membership.mem I T.t)

include ht in
private theorem ker_le : RingHom.ker (algebraMap A R) <= RingHom.ker (Ideal.Quotient.mk I) := by
  intro a ha
  refine Exists.elim ((T.ker a).mp (RingHom.mem_ker.mp ha)) (fun b hb => ?_)
  apply RingHom.mem_ker.mpr
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [hb]
  exact I.mul_mem_right b ht

private def quotientMap (ht : Membership.mem I T.t) :
    RingHom R (HasQuotient.Quotient A I) :=
  (algebraMap A R).liftOfSurjective T.onto (Subtype.mk (Ideal.Quotient.mk I) (T.ker_le I ht))

/-- The action of the special fiber ring on a quotient supported there. -/
@[instance_reducible]
def quotientAction (ht : Membership.mem I T.t) : Module R (HasQuotient.Quotient A I) :=
  Module.compHom _ (T.quotientMap I ht)

theorem quotientTower :
    let := T.quotientAction I ht
    IsScalarTower A R (HasQuotient.Quotient A I) := by
  let := T.quotientAction I ht
  apply IsScalarTower.of_algebraMap_smul
  intro a v
  have eq : HSMul.hSMul (algebraMap A R a) v = Ideal.Quotient.mk I a * v := by
    change T.quotientMap I ht (algebraMap A R a) * v = _
    rw [quotientMap, RingHom.liftOfSurjective_comp_apply]
  rw [eq, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

/-- The ordinary obstruction detects the existence of an actual lifted ideal. -/
theorem obstruction_ideal_iff :
    let := T.quotientAction I ht
    let := T.quotientTower I ht
    T.obstruction (HasQuotient.Quotient A I) = 0 <-> Exists (I.IsIdealLift T.t) := by
  let := T.quotientAction I ht
  let := T.quotientTower I ht
  exact (T.obstruction_zero_iff _).trans (I.lift_iff_ideal T.t)

/-- The diagonal sum of the obstruction on copies tests the same lifted ideal,
with the exception where the multiplicity is zero in the field. -/
theorem diagonalSum_ideal_iff (K : Type u) [Field K] [Algebra K R] (m : Nat) (hm : 0 < m) :
    let := T.quotientAction I ht
    let := T.quotientTower I ht
    T.diagonalSum (HasQuotient.Quotient A I) m = 0 <->
      (m : K) = 0 \/ Exists (I.IsIdealLift T.t) := by
  let := T.quotientAction I ht
  let := T.quotientTower I ht
  exact (T.diagonalSum_detects (HasQuotient.Quotient A I) K m hm).trans
    (or_congr_right (I.lift_iff_ideal T.t))

/-- On a closed point the obstruction vanishes precisely outside the square
of the defining maximal ideal. -/
theorem obstruction_point_iff [I.IsMaximal] :
    let := T.quotientAction I ht
    let := T.quotientTower I ht
    T.obstruction (HasQuotient.Quotient A I) = 0 <->
      Not (Membership.mem (I ^ 2) T.t) :=
  (T.obstruction_ideal_iff I ht).trans (I.exists_lift_maximal_iff (Subtype.mk T.t ht))

/-- For any ideal the obstruction can be tested by possibly different
global conormal functionals at each closed point. -/
theorem obstruction_readings_iff :
    let := T.quotientAction I ht
    let := T.quotientTower I ht
    T.obstruction (HasQuotient.Quotient A I) = 0 <->
      forall J : Ideal (HasQuotient.Quotient A I), J.IsMaximal ->
        Exists fun f : Dual (HasQuotient.Quotient A I) I.Cotangent =>
          Not (Membership.mem J (f (I.toCotangent (Subtype.mk T.t ht)))) :=
  (T.obstruction_ideal_iff I ht).trans (I.exists_lift_iff_readings (Subtype.mk T.t ht))

/-- When the conormal is projective and the multiplicity survives in
the field, the diagonal test is equivalent to nonvanishing in every fiber. -/
theorem diagonalSum_fibers_iff [Module.Projective (HasQuotient.Quotient A I) I.Cotangent]
    (K : Type u) [Field K] [Algebra K R] (m : Nat) (hm : 0 < m) (live : Not ((m : K) = 0)) :
    let := T.quotientAction I ht
    let := T.quotientTower I ht
    T.diagonalSum (HasQuotient.Quotient A I) m = 0 <->
      forall J : Ideal (HasQuotient.Quotient A I), J.IsMaximal ->
        Not (Membership.mem (HSMul.hSMul J
          (Top.top : Submodule (HasQuotient.Quotient A I) I.Cotangent))
          (I.toCotangent (Subtype.mk T.t ht))) :=
  (T.diagonalSum_ideal_iff I ht K m hm).trans
    ((or_iff_right live).trans (I.exists_lift_iff_fibers (Subtype.mk T.t ht)))

end Module.PrincipalThickening

end
