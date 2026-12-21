/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Homology.ConormalLift
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# First-order ideal lifts on a scheme

The defining ideal on each affine open has the prescribed reduction and
colon. For these lifts, a containment on principal opens suffices for
the equality required of an ideal sheaf. The resulting ideal sheaf gives
a closed immersion with the specified ideals of sections.
-/

set_option autoImplicit false
noncomputable section
universe u v

namespace Ideal

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    {I J : Ideal A} {K L : Ideal B} {s : A} {t : B}

theorem IsIdealLift.le (h : I.IsIdealLift s J) : J <= I := by
  intro a ha
  exact (h.2 a).mp (J.mul_mem_left s ha)

/-- No flatness hypothesis on the ring map is needed. -/
theorem IsIdealLift.map_eq (f : RingHom A B) (param : f s = t)
    (base : I.map f = K) (h : I.IsIdealLift s J) (k : K.IsIdealLift t L)
    (incl : J.map f <= L) : J.map f = L := by
  have span : (Ideal.span ({s} : Set A)).map f = Ideal.span ({t} : Set B) := by
    rw [Ideal.map_span, Set.image_singleton, param]
  have sum : J.map f + Ideal.span ({t} : Set B) = K := by
    rw [<- span, Ideal.add_eq_sup, <- Ideal.map_sup, <- Ideal.add_eq_sup, h.1, base]
  have mult : Ideal.span ({t} : Set B) * K <= J.map f := by
    have a : Ideal.span ({s} : Set A) * I <= J :=
      Ideal.span_singleton_mul_le_iff.mpr (fun x hx => (h.2 x).mpr hx)
    rw [<- span, <- base, <- Ideal.map_mul]
    exact Ideal.map_mono a
  apply le_antisymm incl
  intro a ha
  have hx := k.le ha
  rw [<- sum, Ideal.add_eq_sup, Submodule.mem_sup] at hx
  refine Exists.elim hx (fun x h1 => Exists.elim h1.2 (fun y h2 => ?_))
  refine Exists.elim (Ideal.mem_span_singleton.mp h2.1) (fun b hb => ?_)
  have z : Membership.mem L (t * b) := by
    rw [<- hb]
    have z := L.sub_mem ha (incl h1.1)
    rwa [<- h2.2, add_comm x y, add_sub_cancel_right] at z
  rw [<- h2.2, hb]
  exact (J.map f).add_mem h1.1 (Ideal.span_singleton_mul_le_iff.mp mult b ((k.2 b).mp z))

/-- Kernel of a linear functional on an ideal, viewed as an ambient ideal. -/
def readingKernel (I : Ideal A)
    (d : LinearMap (RingHom.id A) I (HasQuotient.Quotient A I)) : Ideal A :=
  (LinearMap.ker d).map I.subtype

theorem mem_readingKernel (d : LinearMap (RingHom.id A) I (HasQuotient.Quotient A I))
    (x : I) : Membership.mem (I.readingKernel d) x.val <-> d x = 0 := by
  constructor
  next =>
    intro h
    refine Exists.elim (Submodule.mem_map.mp h) (fun y hy => ?_)
    rw [<- show y = x from Subtype.ext hy.2]
    exact hy.1
  next => exact fun h => Exists.intro x (And.intro h rfl)

theorem readingKernel_lifts (d : LinearMap (RingHom.id A) I (HasQuotient.Quotient A I))
    (x : I) (one : d x = 1) : I.IsIdealLift x.val (I.readingKernel d) := by
  have sub : I.readingKernel d <= I := by
    intro a ha
    refine Exists.elim (Submodule.mem_map.mp ha) (fun y hy => ?_)
    rw [<- hy.2]
    exact y.property
  constructor
  next =>
    rw [Ideal.add_eq_sup]
    have le : Ideal.span ({x.val} : Set A) <= I := by
      intro a ha
      refine Exists.elim (Ideal.mem_span_singleton.mp ha) (fun b hb => ?_)
      rw [hb]
      exact I.mul_mem_right b x.property
    apply le_antisymm (sup_le sub le)
    intro a ha
    let y : I := Subtype.mk a ha
    refine Exists.elim (Ideal.Quotient.mk_surjective (d y)) (fun b hb => ?_)
    rw [Submodule.mem_sup]
    refine Exists.intro (y - HSMul.hSMul b x).val (And.intro ?_
      (Exists.intro (b * x.val) (And.intro ?_ ?_)))
    next =>
      rw [mem_readingKernel, map_sub, map_smul, one, Algebra.smul_def, mul_one,
        Ideal.Quotient.algebraMap_eq, hb, sub_self]
    next => exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    next => exact sub_add_cancel a (b * x.val)
  next =>
    intro b
    rw [mul_comm]
    change Membership.mem (I.readingKernel d) (HSMul.hSMul b x).val <-> _
    rw [mem_readingKernel, map_smul, one, Algebra.smul_def, mul_one,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]

/-- Recover a normalized functional with precisely the given lifted ideal
as its kernel. The functional records the coefficient of the parameter
modulo the lifted ideal. -/
theorem IsIdealLift.reading (h : I.IsIdealLift s J) (hs : Membership.mem I s) :
    Exists fun d : LinearMap (RingHom.id A) I (HasQuotient.Quotient A I) =>
      d (Subtype.mk s hs) = 1 /\ I.readingKernel d = J := by
  have repr (x : I) : Exists fun b => Membership.mem J (x.val - s * b) := by
    have hx : Membership.mem (J + Ideal.span ({s} : Set A)) x.val := by
      rw [h.1]
      exact x.property
    rw [Ideal.add_eq_sup, Submodule.mem_sup] at hx
    refine Exists.elim hx (fun y hy => Exists.elim hy.2 (fun z hz => ?_))
    refine Exists.elim (Ideal.mem_span_singleton.mp hz.1) (fun b hb => ?_)
    refine Exists.intro b ?_
    rw [<- hb, <- hz.2, add_sub_cancel_right]
    exact hy.1
  choose c hc using repr
  have uniq (x : I) (b : A) (hb : Membership.mem J (x.val - s * b)) :
      Ideal.Quotient.mk I (c x) = Ideal.Quotient.mk I b := by
    rw [Ideal.Quotient.eq, <- h.2, mul_sub]
    have e := J.sub_mem hb (hc x)
    rwa [sub_sub_sub_cancel_left] at e
  let d : LinearMap (RingHom.id A) I (HasQuotient.Quotient A I) :=
    { toFun := fun x => Ideal.Quotient.mk I (c x)
      map_add' := by
        intro x y
        rw [<- map_add]
        apply uniq
        change Membership.mem J (x.val + y.val - s * (c x + c y))
        rw [mul_add, add_sub_add_comm]
        exact J.add_mem (hc x) (hc y)
      map_smul' := by
        intro a x
        rw [RingHom.id_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, <- map_mul]
        apply uniq
        change Membership.mem J (a * x.val - s * (a * c x))
        rw [mul_left_comm s, <- mul_sub]
        exact J.mul_mem_left _ (hc x) }
  have zero (x : I) : d x = 0 <-> Membership.mem J x.val := by
    change Ideal.Quotient.mk I (c x) = 0 <-> _
    rw [Ideal.Quotient.eq_zero_iff_mem, <- h.2]
    constructor
    next =>
      intro e
      have a := J.add_mem (hc x) e
      rwa [sub_add_cancel] at a
    next =>
      intro e
      have a := J.sub_mem e (hc x)
      rwa [sub_sub_cancel] at a
  refine Exists.intro d (And.intro ?_ ?_)
  next =>
    refine (uniq (Subtype.mk s hs) 1 ?_).trans (map_one _)
    change Membership.mem J (s - s * 1)
    rw [mul_one, sub_self]
    exact J.zero_mem
  next =>
    apply le_antisymm
    next =>
      intro a ha
      refine Exists.elim (Submodule.mem_map.mp ha) (fun x hx => ?_)
      rw [<- hx.2]
      exact (zero x).mp hx.1
    next =>
      intro a ha
      exact (mem_readingKernel d (Subtype.mk a (h.le ha))).mpr ((zero _).mpr ha)

/-- Equality with the restricted reading follows from kernel containment
when the parameter has reading one. -/
theorem map_reading_iff (f : RingHom A B)
    (le : I <= K.comap f)
    (d : LinearMap (RingHom.id A) I (HasQuotient.Quotient A I))
    (e : LinearMap (RingHom.id B) K (HasQuotient.Quotient B K))
    (x : I) (dx : d x = 1) (ex : e (Subtype.mk (f x.val) (le x.property)) = 1) :
    (I.readingKernel d).map f <= K.readingKernel e <->
      forall y : I, e (Subtype.mk (f y.val) (le y.property)) = Ideal.quotientMap K f le (d y) := by
  rw [Ideal.map_le_iff_le_comap]
  constructor
  next =>
    intro h y
    refine Exists.elim (Ideal.Quotient.mk_surjective (d y)) (fun b hb => ?_)
    let z := y - HSMul.hSMul b x
    have dz : d z = 0 := by
      unfold z
      rw [map_sub, map_smul, dx, Algebra.smul_def, mul_one,
        Ideal.Quotient.algebraMap_eq, hb, sub_self]
    let r (v : I) : K := Subtype.mk (f v.val) (le v.property)
    have ez : e (r z) = 0 :=
      (mem_readingKernel e _).mp (h ((mem_readingKernel d z).mpr dz))
    have rz : r z = r y - HSMul.hSMul (f b) (r x) := by
      apply Subtype.ext
      change f (y.val - b * x.val) = f y.val - f b * f x.val
      rw [map_sub, map_mul]
    change e (r x) = 1 at ex
    rw [rz, map_sub, map_smul, ex, Algebra.smul_def, mul_one, sub_eq_zero] at ez
    rw [<- hb, Ideal.quotientMap_mk]
    exact ez
  next =>
    intro h a ha
    refine Exists.elim (Submodule.mem_map.mp ha) (fun y hy => ?_)
    rw [<- hy.2]
    apply (mem_readingKernel e (Subtype.mk (f y.val) (le y.property))).mpr
    rw [h, LinearMap.mem_ker.mp hy.1, map_zero]

end Ideal

namespace AlgebraicGeometry.Scheme.IdealSheafData
open CategoryTheory
local macro "ssMap" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme.IdealSheafData "subscheme\u03b9")
local macro "ssKer" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme.IdealSheafData "ker_subscheme\u03b9")

variable {X : Scheme.{u}} (I : X.IdealSheafData)
    (s : X.presheaf.obj (Opposite.op (Top.top : X.Opens)))

/-- The value of the global thickening parameter on an affine open. -/
def affineValue (U : X.affineOpens) : X.presheaf.obj (Opposite.op U.val) :=
  X.presheaf.map (homOfLE (show U.val <= Top.top from le_top)).op s

private theorem value_basicOpen (U : X.affineOpens) (f : X.presheaf.obj (Opposite.op U.val)) :
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (affineValue s U) =
      affineValue s (X.affineBasicOpen f) := by
  unfold affineValue
  change ((X.presheaf.map _).hom.comp (X.presheaf.map _).hom) s = _
  rw [<- CommRingCat.hom_comp, <- Functor.map_comp]
  rfl

/-- A lift on every affine open. The equation on ideals uses the kernel
of the actual morphism, so fixes the reduction and the colon ideal. -/
def HasClosedLift : Prop :=
  Exists fun Y : Scheme.{u} => Exists fun j : Quiver.Hom Y X =>
    IsClosedImmersion j /\
      forall U : X.affineOpens, (I.ideal U).IsIdealLift (affineValue s U) (j.ker.ideal U)

/-- A one-sided condition on principal restrictions suffices to recover
a closed immersion with exactly the given lifted ideals. -/
theorem closed_of_containment
    (J : forall U : X.affineOpens, Ideal (X.presheaf.obj (Opposite.op U.val)))
    (lift : forall U, (I.ideal U).IsIdealLift (affineValue s U) (J U))
    (compatible : forall (U : X.affineOpens) (f : X.presheaf.obj (Opposite.op U.val)),
      (J U).map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom <= J (X.affineBasicOpen f)) :
    Exists fun Y : Scheme.{u} => Exists fun j : Quiver.Hom Y X =>
      IsClosedImmersion j /\ forall U, j.ker.ideal U = J U := by
  let L : X.IdealSheafData :=
    { ideal := J
      map_ideal_basicOpen := fun U f =>
        Ideal.IsIdealLift.map_eq _ (value_basicOpen s U f) (I.map_ideal_basicOpen U f)
          (lift U) (lift (X.affineBasicOpen f)) (compatible U f) }
  refine Exists.intro L.subscheme (Exists.intro (ssMap L) (And.intro inferInstance ?_))
  intro U
  rw [ssKer]

/-- A linear functional on each affine piece of the special ideal. -/
abbrev ReadingFamily :=
  forall U : X.affineOpens, LinearMap (RingHom.id (X.presheaf.obj (Opposite.op U.val)))
    (I.ideal U) (HasQuotient.Quotient _ (I.ideal U))

/-- Zero readings must restrict to zero readings. -/
def PreservesZeros (d : I.ReadingFamily) : Prop :=
  forall (U : X.affineOpens) (f : X.presheaf.obj (Opposite.op U.val)),
    ((I.ideal U).readingKernel (d U)).map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom <=
      (I.ideal (X.affineBasicOpen f)).readingKernel (d (X.affineBasicOpen f))

/-- A normalization on the parameter and one-sided compatibility
of the kernels are necessary and sufficient for a closed lift. -/
theorem closed_iff_readings (hs : forall U, Membership.mem (I.ideal U) (affineValue s U)) :
    I.HasClosedLift s <->
      Exists fun d : I.ReadingFamily =>
        (forall U, d U (Subtype.mk _ (hs U)) = 1) /\ I.PreservesZeros d := by
  constructor
  next =>
    intro h
    refine Exists.elim h (fun Y hY => Exists.elim hY (fun j hj => ?_))
    choose d hd using fun U => (hj.2 U).reading (hs U)
    refine Exists.intro d (And.intro (fun U => (hd U).1) ?_)
    intro U f
    rw [(hd U).2, (hd _).2, j.ker.map_ideal_basicOpen]
    exact le_rfl
  next =>
    intro h
    refine Exists.elim h (fun d hd => ?_)
    have lift (U) := Ideal.readingKernel_lifts (d U) (Subtype.mk _ (hs U)) (hd.1 U)
    refine Exists.elim (I.closed_of_containment s _ lift hd.2)
      (fun Y hY => Exists.elim hY (fun j hj => ?_))
    refine Exists.intro Y (Exists.intro j (And.intro hj.1 ?_))
    intro U
    rw [hj.2 U]
    exact lift U

/-- Discrepancies at every principal restriction, with one value per
section of the original ideal. -/
abbrev Discrepancies :=
  forall (U : X.affineOpens) (f : X.presheaf.obj (Opposite.op U.val)),
    (I.ideal U) -> HasQuotient.Quotient _ (I.ideal (X.affineBasicOpen f))

private theorem basic_le (U : X.affineOpens) (f : X.presheaf.obj (Opposite.op U.val)) :
    I.ideal U <= (I.ideal (X.affineBasicOpen f)).comap
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom :=
  Ideal.map_le_iff_le_comap.mp (I.map_ideal_basicOpen U f).le

/-- Subtract the transported reading from the reading of the restriction. -/
def differences : AddMonoidHom I.ReadingFamily I.Discrepancies where
  toFun d U f y :=
    d (X.affineBasicOpen f)
        (Subtype.mk _ (I.basic_le U f y.property)) -
      Ideal.quotientMap (I.ideal (X.affineBasicOpen f))
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.basic_le U f) (d U y)
  map_zero' := by
    funext U f y
    simp
  map_add' := by
    intro d e
    funext U f y
    simp only [Pi.add_apply, LinearMap.add_apply, map_add, add_sub_add_comm]

variable (hs : forall U, Membership.mem (I.ideal U) (affineValue s U))

/-- All local readings take the parameter to one. -/
def Normalized (hs : forall U, Membership.mem (I.ideal U) (affineValue s U))
    (d : I.ReadingFamily) : Prop :=
  forall U, d U (Subtype.mk _ (hs U)) = 1

theorem differences_zero_iff (d : I.ReadingFamily) (hd : I.Normalized s hs d) :
    I.differences d = 0 <-> I.PreservesZeros d := by
  have localEq (U : X.affineOpens) (f : X.presheaf.obj (Opposite.op U.val)) :
      (((I.ideal U).readingKernel (d U)).map
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom <=
        (I.ideal (X.affineBasicOpen f)).readingKernel (d (X.affineBasicOpen f))) <->
      forall y : I.ideal U, I.differences d U f y = 0 := by
    let x : I.ideal U := Subtype.mk _ (hs U)
    let z : I.ideal (X.affineBasicOpen f) := Subtype.mk _ (I.basic_le U f x.property)
    have eq : z = Subtype.mk _ (hs (X.affineBasicOpen f)) :=
      Subtype.ext (value_basicOpen s U f)
    have one : d (X.affineBasicOpen f) z = 1 := by rw [eq]; exact hd _
    refine Iff.trans (Ideal.map_reading_iff _ (I.basic_le U f) _ _ x (hd U) one) ?_
    apply forall_congr'
    intro y
    exact sub_eq_zero.symm
  constructor
  next =>
    intro zero U f
    exact (localEq U f).mpr (fun y => by rw [zero]; rfl)
  next =>
    intro h
    funext U f y
    exact (localEq U f).mp (h U f) y

/-- Changes of readings that do not alter the prescribed parameter value. -/
def changes (hs : forall U, Membership.mem (I.ideal U) (affineValue s U)) :
    AddSubgroup I.ReadingFamily where
  carrier := {d | forall U, d U (Subtype.mk _ (hs U)) = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro a b ha hb U
    rw [Pi.add_apply, LinearMap.add_apply, ha U, hb U, add_zero]
  neg_mem' := by
    intro a ha U
    rw [Pi.neg_apply, LinearMap.neg_apply, ha U, neg_zero]

/-- Differences of allowed changes on all basic opens simultaneously. -/
def correctable (hs : forall U, Membership.mem (I.ideal U) (affineValue s U)) :
    AddSubgroup I.Discrepancies :=
  (I.changes s hs).map I.differences

/-- Class of the differences modulo the differences of allowed changes. -/
def descentClass (hs : forall U, Membership.mem (I.ideal U) (affineValue s U))
    (d : I.ReadingFamily) : HasQuotient.Quotient I.Discrepancies (I.correctable s hs) :=
  QuotientAddGroup.mk (I.differences d)

private theorem change_mem {d e : I.ReadingFamily}
    (hd : I.Normalized s hs d) (he : I.Normalized s hs e) :
    Membership.mem (I.changes s hs) (d - e) := by
  intro U
  rw [Pi.sub_apply, LinearMap.sub_apply, hd U, he U, sub_self]

theorem descentClass_independent {d e : I.ReadingFamily}
    (hd : I.Normalized s hs d) (he : I.Normalized s hs e) :
    I.descentClass s hs d = I.descentClass s hs e := by
  unfold descentClass
  rw [<- sub_eq_zero, <- QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  exact Exists.intro (d - e) (And.intro (I.change_mem s hs hd he) (map_sub I.differences d e))

theorem descentClass_zero_iff (d : I.ReadingFamily) (hd : I.Normalized s hs d) :
    I.descentClass s hs d = 0 <-> I.HasClosedLift s := by
  rw [I.closed_iff_readings s hs]
  constructor
  next =>
    intro h
    rw [descentClass, QuotientAddGroup.eq_zero_iff] at h
    refine Exists.elim h (fun c hc => ?_)
    have one : I.Normalized s hs (d - c) := by
      intro U
      rw [Pi.sub_apply, LinearMap.sub_apply, hd U, hc.1 U, sub_zero]
    refine Exists.intro (d - c) (And.intro one ?_)
    apply (I.differences_zero_iff s hs _ one).mp
    rw [map_sub, hc.2, sub_self]
  next =>
    intro h
    refine Exists.elim h (fun e he => ?_)
    rw [I.descentClass_independent s hs hd (show I.Normalized s hs e from he.1),
      descentClass, (I.differences_zero_iff s hs e he.1).mpr he.2]
    rfl

/-- Evaluate a compatible family on the global parameter. -/
def parameterMap (hs : forall U, Membership.mem (I.ideal U) (affineValue s U)) :
    AddMonoidHom I.differences.ker
      (forall U : X.affineOpens, HasQuotient.Quotient _ (I.ideal U)) where
  toFun d U := d.val U (Subtype.mk _ (hs U))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The class of the simultaneous unit. It is defined even if no local
normalized readings are available. -/
def globalClass (hs : forall U, Membership.mem (I.ideal U) (affineValue s U)) :
    HasQuotient.Quotient (forall U : X.affineOpens, HasQuotient.Quotient _ (I.ideal U))
      (I.parameterMap s hs).range :=
  QuotientAddGroup.mk 1

theorem globalClass_zero_iff : I.globalClass s hs = 0 <-> I.HasClosedLift s := by
  rw [globalClass, QuotientAddGroup.eq_zero_iff, I.closed_iff_readings s hs]
  constructor
  next =>
    intro h
    refine Exists.elim h (fun d hd => ?_)
    have one : I.Normalized s hs d.val := fun U => congrFun hd U
    exact Exists.intro d.val (And.intro one
      ((I.differences_zero_iff s hs d.val one).mp d.property))
  next =>
    intro h
    refine Exists.elim h (fun d hd => ?_)
    exact Exists.intro (Subtype.mk d ((I.differences_zero_iff s hs d hd.1).mpr hd.2))
      (funext hd.1)

/-- Separate the tests on all affine opens from the one remaining
compatibility test. Any choice of normalized readings suffices. -/
theorem closed_iff_local_and_descent :
    I.HasClosedLift s <->
      (forall U, Exists ((I.ideal U).IsIdealLift (affineValue s U))) /\
      forall d, I.Normalized s hs d -> I.descentClass s hs d = 0 := by
  constructor
  next =>
    intro h
    refine And.intro ?_ (fun d hd => (I.descentClass_zero_iff s hs d hd).mpr h)
    refine Exists.elim h (fun Y hY => Exists.elim hY (fun j hj => ?_))
    exact fun U => Exists.intro _ (hj.2 U)
  next =>
    intro h
    choose J hJ using h.1
    choose d hd using fun U => (hJ U).reading (hs U)
    have one : I.Normalized s hs d := fun U => (hd U).1
    exact (I.descentClass_zero_iff s hs d one).mp (h.2 d one)

/-- For projective affine conormals the local condition is nonvanishing
in each closed fiber. The global condition remains simultaneous. -/
theorem globalClass_zero_iff_fibers_and_descent
    [forall U, Module.Projective (HasQuotient.Quotient _ (I.ideal U)) (I.ideal U).Cotangent] :
    I.globalClass s hs = 0 <->
      (forall (U : X.affineOpens) (J : Ideal (HasQuotient.Quotient _ (I.ideal U))),
        J.IsMaximal -> Not (Membership.mem (HSMul.hSMul J
          (Top.top : Submodule (HasQuotient.Quotient _ (I.ideal U)) (I.ideal U).Cotangent))
          ((I.ideal U).toCotangent (Subtype.mk _ (hs U))))) /\
      forall d, I.Normalized s hs d -> I.descentClass s hs d = 0 := by
  rw [I.globalClass_zero_iff s hs, I.closed_iff_local_and_descent s hs]
  exact and_congr_left' (forall_congr' fun U =>
    (I.ideal U).exists_lift_iff_fibers (Subtype.mk _ (hs U)))

end AlgebraicGeometry.Scheme.IdealSheafData
end
