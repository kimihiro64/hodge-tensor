/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Homology.ExtRetraction
import LegendreTensor.Mathlib.Algebra.Homology.FirstOrderLift

/-!
# A first-order lifting obstruction in the reduced category

Splice the reduced presentation with the exact sequence of reduced
relations. Its class is independent of the presentation and vanishes
exactly when the original module admits a first-order lift.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Abelian Module ModuleCat

universe u

namespace Module.FirstOrderPresentation

local macro "extOf" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080")
local macro "ofBij" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080_bijective")
local macro "ofComp" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080_comp_mk\u2080")
local macro "connKernel" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext
    "contravariant_sequence_exact\u2081")

attribute [local instance] addP modP projective addF modF redF towerF addW modW redW towerW

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] {t : A}
    {M N : Type u} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower A R M]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower A R N]
    (D : FirstOrderPresentation M R t) (E : FirstOrderPresentation N R t)

private theorem split_iff {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] [AddCommGroup Z] [Module R Z]
    (i : LinearMap (RingHom.id R) X Y) (p : LinearMap (RingHom.id R) Y Z)
    (z : p.comp i = 0) (hs : (shortComplexOfCompEqZero i p z).ShortExact) :
    hs.extClass = 0 <->
      Exists fun r : LinearMap (RingHom.id R) Y X => r.comp i = LinearMap.id := by
  constructor
  next =>
    intro h
    let a : Ext.{u} (of R X) (of R X) 0 := extOf (CategoryStruct.id (of R X))
    have v : hs.extClass.comp a (add_zero 1) = 0 := by rw [h, Ext.zero_comp]
    refine Exists.elim (connKernel hs (of R X) a (add_zero 1) v) (fun b hb => ?_)
    refine Exists.elim ((ofBij (of R Y) (of R X)).2 b) (fun r hr => ?_)
    refine Exists.intro r.hom ?_
    change (extOf (ofHom i)).comp b (zero_add 0) = a at hb
    rw [<- hr, ofComp] at hb
    exact congrArg ModuleCat.Hom.hom ((ofBij (of R X) (of R X)).1 hb)
  next =>
    intro h
    refine Exists.elim h (fun r hr => ?_)
    have s := hs.extClass_comp
    have w : (hs.extClass.comp (extOf (ofHom i)) (add_zero 1)).comp
        (extOf (ofHom r)) (add_zero 1) = 0 := by
      rw [show hs.extClass.comp (extOf (ofHom i)) (add_zero 1) = 0 from s, Ext.zero_comp]
    rw [Ext.comp_assoc_of_third_deg_zero, ofComp, <- ofHom_comp, hr] at w
    simpa using w

omit [IsScalarTower A R M] in
private theorem rel_zero : D.maps.rel.comp D.maps.inc = 0 := by
  apply LinearMap.ext
  intro v
  exact (D.maps.exact_pair D.surj D.rg D.rh _).mpr (Exists.intro v rfl)

omit [IsScalarTower A R M] in
private theorem relations_short :
    (shortComplexOfCompEqZero D.maps.inc D.maps.rel D.rel_zero).ShortExact :=
  shortComplex_shortExact _ (D.maps.exact_pair D.surj D.rg D.rh)
    (D.maps.inc_injective D.surj D.rh D.ann) (D.maps.rel_surjective D.rg)

omit [IsScalarTower A R M] in
private theorem cover_short : D.maps.proj.shortComplexKer.ShortExact :=
  LinearMap.shortExact_shortComplexKer (D.maps.proj_surjective D.surj)

/-- The two-extension on the special fiber, with middle terms the
reductions of the generators and the relations. -/
def obstruction : Ext.{u} (of R M) (of R M) 2 :=
  D.cover_short.extClass.comp D.relations_short.extClass (show 1 + 1 = 2 from rfl)

/-- Vanishing is necessary and sufficient, for this actual presentation. -/
theorem obstruction_zero_iff (onto : Function.Surjective (algebraMap A R))
    (ht : algebraMap A R t = 0) :
    D.obstruction = 0 <-> HasFirstOrderLift t M := by
  rw [<- D.maps.retract_iff D.surj D.rh onto,
    <- split_iff D.maps.inc D.maps.rel D.rel_zero D.relations_short]
  unfold obstruction
  constructor
  next =>
    intro h
    have : Module.Projective R D.F := D.rg.projective R onto ht
    have : CategoryTheory.Projective (of R D.F) := projective_of_categoryTheory_projective _
    refine Exists.elim (connKernel D.cover_short (of R M) D.relations_short.extClass
      (show 1 + 1 = 2 from rfl) h) (fun b hb => ?_)
    rw [<- hb, Ext.eq_zero_of_projective b, Ext.comp_zero]
  next => intro h; rw [h, Ext.comp_zero]

private theorem comparison (onto : Function.Surjective (algebraMap A R))
    (f : LinearMap (RingHom.id R) M N) :
    Exists fun u : LinearMap (RingHom.id R) D.F E.F =>
    Exists fun v : LinearMap (RingHom.id R) D.W E.W =>
    Exists fun w : LinearMap (RingHom.id R) (LinearMap.ker D.maps.proj)
        (LinearMap.ker E.maps.proj) =>
      E.maps.proj.comp u = f.comp D.maps.proj /\
      (LinearMap.ker E.maps.proj).subtype.comp w = u.comp (LinearMap.ker D.maps.proj).subtype /\
      v.comp D.maps.inc = E.maps.inc.comp f /\
      E.maps.rel.comp v = w.comp D.maps.rel := by
  refine Exists.elim (Module.projective_lifting_property E.p
    ((f.restrictScalars A).comp D.p) E.surj) (fun a ha => ?_)
  have cover (x : D.P) : E.p (a x) = f (D.p x) := DFunLike.congr_fun ha x
  have preserves : forall x, Membership.mem (LinearMap.ker D.p) x ->
      Membership.mem (LinearMap.ker E.p) (a x) := by
    intro x hx
    rw [LinearMap.mem_ker, cover, LinearMap.mem_ker.mp hx, map_zero]
  let b := a.restrict preserves
  refine Exists.elim (D.rg.factor (E.g.comp a) E.rg.killed) (fun u0 hu => ?_)
  refine Exists.elim (D.rh.factor (E.h.comp b) E.rh.killed) (fun v0 hv => ?_)
  let u := LinearMap.extendScalarsOfSurjective onto u0
  let v := LinearMap.extendScalarsOfSurjective onto v0
  have ug (x : D.P) : u (D.g x) = E.g (a x) := DFunLike.congr_fun hu x
  have vh (x : LinearMap.ker D.p) : v (D.h x) = E.h (b x) := DFunLike.congr_fun hv x
  have sq (x : D.F) : E.maps.proj (u x) = f (D.maps.proj x) := by
    refine Exists.elim (D.rg.1 x) (fun y hy => ?_)
    rw [<- hy, ug, D.maps.proj_eq, E.maps.proj_eq, cover]
  have mem : forall x, Membership.mem (LinearMap.ker D.maps.proj) x ->
      Membership.mem (LinearMap.ker E.maps.proj) (u x) := by
    intro x hx
    rw [LinearMap.mem_ker, sq, LinearMap.mem_ker.mp hx, map_zero]
  let w := u.restrict mem
  refine Exists.intro u (Exists.intro v (Exists.intro w
    (And.intro (LinearMap.ext sq) (And.intro rfl (And.intro ?_ ?_)))))
  next =>
    apply LinearMap.ext
    intro m
    refine Exists.elim (D.surj m) (fun x hx => ?_)
    rw [<- hx, LinearMap.comp_apply, LinearMap.comp_apply, D.maps.inc_eq, vh,
      <- cover, E.maps.inc_eq]
    exact congrArg E.h (Subtype.ext (map_smul a t x))
  next =>
    apply LinearMap.ext
    intro z
    refine Exists.elim (D.rh.1 z) (fun x hx => ?_)
    apply Subtype.ext
    rw [<- hx, LinearMap.comp_apply, LinearMap.comp_apply, vh, E.maps.rel_eq]
    change E.g (a x.val) = u (D.maps.rel (D.h x)).val
    rw [D.maps.rel_eq, ug]

/-- Changing the module and the presentation induces the same Yoneda
class by pushforward on the left or pullback on the right. -/
theorem obstruction_naturality (onto : Function.Surjective (algebraMap A R))
    (f : LinearMap (RingHom.id R) M N) :
    D.obstruction.comp (extOf (ofHom f)) (add_zero 2) =
      (extOf (ofHom f)).comp E.obstruction (zero_add 2) := by
  refine Exists.elim (D.comparison E onto f) (fun u hu => Exists.elim hu (fun v hv =>
    Exists.elim hv (fun w hw => ?_)))
  have left : D.cover_short.extClass.comp (extOf (ofHom w)) (add_zero 1) =
      (extOf (ofHom f)).comp E.cover_short.extClass (zero_add 1) := by
    let l : Quiver.Hom D.maps.proj.shortComplexKer E.maps.proj.shortComplexKer :=
      ShortComplex.homMk (ofHom w) (ofHom u) (ofHom f)
        (congrArg ofHom hw.2.1) (congrArg ofHom hw.1)
    exact ShortComplex.ShortExact.extClass_naturality D.cover_short E.cover_short l
  have right : D.relations_short.extClass.comp (extOf (ofHom f)) (add_zero 1) =
      (extOf (ofHom w)).comp E.relations_short.extClass (zero_add 1) := by
    let k : Quiver.Hom (shortComplexOfCompEqZero D.maps.inc D.maps.rel D.rel_zero)
        (shortComplexOfCompEqZero E.maps.inc E.maps.rel E.rel_zero) :=
      ShortComplex.homMk (ofHom f) (ofHom v) (ofHom w)
        (congrArg ofHom hw.2.2.1.symm) (congrArg ofHom hw.2.2.2)
    exact ShortComplex.ShortExact.extClass_naturality D.relations_short E.relations_short k
  unfold obstruction
  rw [Ext.comp_assoc_of_third_deg_zero, right, <- Ext.comp_assoc_of_second_deg_zero,
    left, Ext.comp_assoc (extOf (ofHom f)) E.cover_short.extClass E.relations_short.extClass
      (zero_add 1) rfl (show 0 + 1 + 1 = 2 from rfl)]

theorem obstruction_independent (D' : FirstOrderPresentation M R t)
    (onto : Function.Surjective (algebraMap A R)) : D.obstruction = D'.obstruction := by
  simpa using D.obstruction_naturality D' onto LinearMap.id

end Module.FirstOrderPresentation

namespace Module

/-- A principal square-zero extension in which the annihilator of the
parameter is exactly the ideal of reduction. -/
structure PrincipalThickening (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] where
  /-- The parameter defining the closed fiber. -/
  t : A
  /-- Every scalar of R lifts to A. -/
  onto : Function.Surjective (algebraMap A R)
  /-- The parameter generates the ideal of reduction. -/
  ker : forall a, algebraMap A R a = 0 <-> Dvd.dvd t a
  /-- The annihilator of the parameter equals the ideal of reduction. -/
  ann : forall a, t * a = 0 <-> algebraMap A R a = 0

namespace PrincipalThickening

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (T : PrincipalThickening A R)
    (M : Type u) [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower A R M]
    {N : Type u} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower A R N]

theorem parameter_zero : algebraMap A R T.t = 0 := (T.ker T.t).mpr (dvd_refl _)

theorem square_zero : T.t * T.t = 0 := (T.ann _).mpr T.parameter_zero

private def presentation : FirstOrderPresentation M R T.t :=
  Classical.choice (firstOrderPresentation_nonempty M R T.onto T.ker
    (fun a h => (T.ann a).mp h))

/-- The canonical obstruction in the category over the quotient. -/
def obstruction : Ext.{u} (of R M) (of R M) 2 := (T.presentation M).obstruction

theorem obstruction_eq (D : FirstOrderPresentation M R T.t) :
    T.obstruction M = D.obstruction :=
  (T.presentation M).obstruction_independent D T.onto

theorem obstruction_zero_iff :
    T.obstruction M = 0 <-> HasFirstOrderLift T.t M :=
  (T.presentation M).obstruction_zero_iff T.onto T.parameter_zero

local macro "extOf" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080")

theorem naturality (f : LinearMap (RingHom.id R) M N) :
    (T.obstruction M).comp (extOf (ofHom f)) (add_zero 2) =
      (extOf (ofHom f)).comp (T.obstruction N) (zero_add 2) :=
  (T.presentation M).obstruction_naturality (T.presentation N) T.onto f

theorem obstruction_commutes (m : Nat) :
    Ext.CommutesWithCopies (copyIn R M m) (copyOut R M m) (T.obstruction (Fin m -> M)) := by
  intro i j
  let f := CategoryStruct.comp (copyOut R M m i) (copyIn R M m j)
  exact (T.naturality (Fin m -> M) f.hom).symm

/-- Sum the diagonal blocks of the actual lifting obstruction. -/
def diagonalSum (m : Nat) :
    Ext.{u} (of R (Fin 1 -> M)) (of R (Fin 1 -> M)) 2 :=
  Finset.sum Finset.univ (fun j =>
    Ext.corner (copyIn R M m) (copyOut R M m) j (T.obstruction (Fin m -> M)))

/-- Exact trace criterion for a sum of copies. -/
theorem diagonalSum_zero_iff (K : Type u) [Field K] [Algebra K R] (m : Nat) (hm : 0 < m) :
    T.diagonalSum M m = 0 <->
      (m : K) = 0 \/ HasFirstOrderLift T.t (Fin m -> M) := by
  unfold diagonalSum
  rw [copyTrace_zero_iff R M m K hm _ (T.obstruction_commutes M m), T.obstruction_zero_iff]

/-- A nonzero module cannot lift if the parameter factors through two
elements which each annihilate the module. -/
theorem obstruction_ne_zero_of_product [Nontrivial M] (a b : A) (ht : T.t = a * b)
    (ha : forall v : M, HSMul.hSMul a v = 0)
    (hb : forall v : M, HSMul.hSMul b v = 0) :
    Not (T.obstruction M = 0) := by
  intro h
  refine Exists.elim ((T.obstruction_zero_iff M).mp h) (fun V hv =>
    Exists.elim hv (fun addV hw => Exists.elim hw (fun modV hq =>
      Exists.elim hq (fun q hq => ?_))))
  refine Exists.elim (exists_ne (0 : M)) (fun m hm => ?_)
  refine Exists.elim (hq.1 m) (fun v hv => ?_)
  have h0 : q (HSMul.hSMul b v) = 0 := by rw [map_smul, hb]
  refine Exists.elim ((hq.2.2 _).mp h0) (fun w hw => ?_)
  apply hm
  rw [<- hv, hq.2.1, ht, mul_smul, <- hw, smul_comm a, <- hq.2.1, map_smul, ha]

local macro "ofComp" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080_comp_mk\u2080")

/-- A split summand inherits vanishing even if the splitting has no
specified lift to the thickening. -/
theorem vanishes_of_retract (i : LinearMap (RingHom.id R) M N)
    (p : LinearMap (RingHom.id R) N M) (split : p.comp i = LinearMap.id)
    (h : T.obstruction N = 0) : T.obstruction M = 0 := by
  have z : (T.obstruction M).comp (extOf (ofHom i)) (add_zero 2) = 0 := by
    rw [T.naturality, h, Ext.comp_zero]
  have v : ((T.obstruction M).comp (extOf (ofHom i)) (add_zero 2)).comp
      (extOf (ofHom p)) (add_zero 2) = 0 := by rw [z, Ext.zero_comp]
  rw [Ext.comp_assoc_of_third_deg_zero, ofComp, <- ofHom_comp, split] at v
  simpa using v

theorem lift_of_retract (i : LinearMap (RingHom.id R) M N)
    (p : LinearMap (RingHom.id R) N M) (split : p.comp i = LinearMap.id)
    (h : HasFirstOrderLift T.t N) : HasFirstOrderLift T.t M :=
  (T.obstruction_zero_iff M).mp
    (T.vanishes_of_retract M i p split ((T.obstruction_zero_iff N).mpr h))

theorem regular_lifts : HasFirstOrderLift T.t R := by
  refine Exists.intro A (Exists.intro inferInstance (Exists.intro inferInstance
    (Exists.intro (Algebra.linearMap A R) (And.intro T.onto (And.intro ?_ ?_)))))
  next => exact fun a => (T.ann a).symm
  next =>
    intro a
    change algebraMap A R a = 0 <-> Exists fun b => T.t * b = a
    rw [T.ker]
    exact Iff.intro (fun h => Exists.elim h (fun b hb => Exists.intro b hb.symm))
      (fun h => Exists.elim h (fun b hb => Exists.intro b hb.symm))

/-- The lift property of a nonempty power does not depend on the multiplicity. -/
theorem power_lifts_iff (I : Type) [Nonempty I] :
    HasFirstOrderLift T.t (I -> M) <-> HasFirstOrderLift T.t M := by
  constructor
  next =>
    intro h
    let i : LinearMap (RingHom.id R) M (I -> M) := LinearMap.pi (fun _ => LinearMap.id)
    exact T.lift_of_retract M i (LinearMap.proj (Classical.arbitrary I)) rfl h
  next =>
    intro h
    refine Exists.elim h (fun V hv => Exists.elim hv (fun addV hw =>
      Exists.elim hw (fun modV he => Exists.elim he (fun q hq => ?_))))
    let f : LinearMap (RingHom.id A) (I -> V) (I -> M) :=
      LinearMap.pi (fun i => q.comp (LinearMap.proj i))
    refine Exists.intro (I -> V) (Exists.intro inferInstance (Exists.intro inferInstance
      (Exists.intro f (And.intro ?_ (And.intro ?_ ?_)))))
    next =>
      intro v
      choose x hx using fun i => hq.1 (v i)
      exact Exists.intro x (funext hx)
    next =>
      intro v
      exact Iff.intro
        (fun e => funext (fun i => (hq.2.1 (v i)).mp (congrFun e i)))
        (fun e => funext (fun i => (hq.2.1 (v i)).mpr (congrFun e i)))
    next =>
      intro v
      constructor
      next =>
        intro e
        choose x hx using fun i => (hq.2.2 (v i)).mp (congrFun e i)
        exact Exists.intro x (funext hx)
      next =>
        intro h
        refine Exists.elim h (fun x hx => ?_)
        exact funext (fun i => (hq.2.2 (v i)).mpr (Exists.intro (x i) (congrFun hx i)))

theorem diagonalSum_detects (K : Type u) [Field K] [Algebra K R] (m : Nat) (hm : 0 < m) :
    T.diagonalSum M m = 0 <-> (m : K) = 0 \/ HasFirstOrderLift T.t M := by
  let : Nonempty (Fin m) := Nonempty.intro (Fin.mk 0 hm)
  rw [T.diagonalSum_zero_iff M K m hm, T.power_lifts_iff M (Fin m)]

/-- For a parameter factoring through two annihilators, every nonempty
finite power has nonzero obstruction. The diagonal sum can still vanish. -/
theorem product_trace_failure [Nontrivial M]
    (a b : A) (ht : T.t = a * b)
    (ha : forall v : M, HSMul.hSMul a v = 0)
    (hb : forall v : M, HSMul.hSMul b v = 0)
    (K : Type u) [Field K] [Algebra K R] (m : Nat) (hm : 0 < m) :
    Not (T.obstruction (Fin m -> M) = 0) /\ (T.diagonalSum M m = 0 <-> (m : K) = 0) := by
  let : Nonempty (Fin m) := Nonempty.intro (Fin.mk 0 hm)
  have bad : Not (HasFirstOrderLift T.t M) :=
    fun h => T.obstruction_ne_zero_of_product M a b ht ha hb ((T.obstruction_zero_iff M).mpr h)
  rw [T.obstruction_zero_iff, T.power_lifts_iff M (Fin m),
    T.diagonalSum_detects M K m hm, or_iff_left bad]
  exact And.intro bad Iff.rfl

end PrincipalThickening
end Module
end
