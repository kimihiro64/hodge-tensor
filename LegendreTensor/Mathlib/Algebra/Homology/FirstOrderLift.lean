/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Lifting a module over a first-order thickening

A presentation turns the lift condition into an extension problem
on the module of relations. The reverse implication constructs the
lift as a quotient of the presenting module.
-/

set_option autoImplicit false
noncomputable section
universe u
namespace Module

variable {A : Type u} [CommRing A] {P L : Type u} [AddCommGroup P] [Module A P]
    [AddCommGroup L] [Module A L]

/-- A reduction with kernel both the image and the kernel of multiplication
by t. In particular the action of t on the source has square zero. -/
def IsFirstOrderReduction (t : A) {M : Type u} [AddCommGroup M] [Module A M]
    (q : LinearMap (RingHom.id A) L M) : Prop :=
  Function.Surjective q /\
  (forall x, q x = 0 <-> HSMul.hSMul t x = 0) /\
  (forall x, q x = 0 <-> Exists fun y => HSMul.hSMul t y = x)

/-- Existence of a module with the prescribed reduction. -/
def HasFirstOrderLift (t : A) (M : Type u) [AddCommGroup M] [Module A M] : Prop :=
  Exists fun V : Type u =>
  Exists fun _addV : AddCommGroup V =>
  Exists fun _modV : Module A V =>
  Exists fun q : LinearMap (RingHom.id A) V M => IsFirstOrderReduction t q

variable {M : Type u} [AddCommGroup M] [Module A M] {t : A}
  (p : LinearMap (RingHom.id A) P M)
  (kill : forall v : M, HSMul.hSMul t v = 0)

/-- Multiplication by t with its codomain restricted to the relations. -/
def relationInclusion (t : A) (kill : forall v : M, HSMul.hSMul t v = 0) :
    LinearMap (RingHom.id A) P (LinearMap.ker p) :=
  (HSMul.hSMul t (LinearMap.id : Module.End A P)).codRestrict (LinearMap.ker p)
    (fun v => LinearMap.mem_ker.mpr (by
      change p (HSMul.hSMul t v) = 0
      rw [map_smul, kill]))

private theorem equal_readings (q : LinearMap (RingHom.id A) L M)
    (hq : IsFirstOrderReduction t q) (x y : L) (h : HSMul.hSMul t x = HSMul.hSMul t y) :
    q x = q y := by
  apply sub_eq_zero.mp
  rw [<- map_sub, hq.2.1, smul_sub, h, sub_self]

/-- Any lift induces a map from the relations by dividing the lifted
relation by t and reducing. Different choices give the same value. -/
theorem HasFirstOrderLift.relation_map [Module.Projective A P]
    (h : HasFirstOrderLift t M) :
    Exists fun d : LinearMap (RingHom.id A) (LinearMap.ker p) M =>
      d.comp (relationInclusion p t kill) = p := by
  refine Exists.elim h (fun V hv => Exists.elim hv (fun addV hm =>
    Exists.elim hm (fun modV hr => Exists.elim hr (fun q hq => ?_))))
  refine Exists.elim (Module.projective_lifting_property q p hq.1) (fun f hf => ?_)
  have div (x : LinearMap.ker p) : Exists fun y => HSMul.hSMul t y = f x.val := by
    rw [<- hq.2.2, <- LinearMap.comp_apply, hf]
    exact x.property
  choose g hg using div
  let d : LinearMap (RingHom.id A) (LinearMap.ker p) M :=
    { toFun := fun x => q (g x)
      map_add' := by
        intro x y
        rw [<- map_add]
        apply equal_readings q hq
        rw [hg, smul_add, hg, hg]
        exact map_add f x.val y.val
      map_smul' := by
        intro r x
        rw [RingHom.id_apply, <- map_smul]
        apply equal_readings q hq
        rw [hg, smul_comm t r, hg]
        exact map_smul f r x.val }
  refine Exists.intro d ?_
  apply LinearMap.ext
  intro v
  change q (g (relationInclusion p t kill v)) = p v
  refine Eq.trans (b := q (f v)) ?_ (DFunLike.congr_fun hf v)
  apply equal_readings q hq
  rw [hg]
  exact map_smul f t v

/-- The kernel of a solution inside the relations gives an actual lift. -/
theorem hasFirstOrderLift_of_relation_map (onto : Function.Surjective p)
    (d : LinearMap (RingHom.id A) (LinearMap.ker p) M)
    (hd : d.comp (relationInclusion p t kill) = p) :
    HasFirstOrderLift t M := by
  let J := (LinearMap.ker d).map (LinearMap.ker p).subtype
  have le : J <= LinearMap.ker p := by
    intro v hv
    refine Exists.elim (Submodule.mem_map.mp hv) (fun x hx => ?_)
    rw [<- hx.2]
    exact x.property
  let q := J.liftQ p le
  have rel (x : LinearMap.ker p) : J.mkQ x.val = 0 <-> d x = 0 := by
    rw [<- LinearMap.mem_ker, Submodule.ker_mkQ]
    constructor
    next =>
      intro h
      refine Exists.elim (Submodule.mem_map.mp h) (fun y hy => ?_)
      rw [<- show y = x from Subtype.ext hy.2]
      exact hy.1
    next => exact fun h => Exists.intro x (And.intro h rfl)
  refine Exists.intro (HasQuotient.Quotient P J)
    (Exists.intro inferInstance (Exists.intro inferInstance (Exists.intro q ?_)))
  have ker (v : P) : q (J.mkQ v) = 0 <-> HSMul.hSMul t (J.mkQ v) = 0 := by
    rw [<- map_smul]
    change p v = 0 <-> J.mkQ (relationInclusion p t kill v).val = 0
    rw [rel, <- LinearMap.comp_apply, hd]
  refine And.intro ?_ (And.intro ?_ ?_)
  next =>
    intro y
    refine Exists.elim (onto y) (fun x hx => ?_)
    exact Exists.intro (J.mkQ x) hx
  next =>
    intro x
    refine Exists.elim (J.mkQ_surjective x) (fun v hv => ?_)
    rw [<- hv]
    exact ker v
  next =>
    intro x
    constructor
    next =>
      intro h
      refine Exists.elim (J.mkQ_surjective x) (fun v hv => ?_)
      have a : p v = 0 := by change q (J.mkQ v) = 0; rw [hv, h]
      let w : LinearMap.ker p := Subtype.mk v a
      refine Exists.elim (onto (d w)) (fun u hu => ?_)
      refine Exists.intro (J.mkQ u) ?_
      rw [<- map_smul, <- hv, <- sub_eq_zero, <- map_sub]
      apply (rel (relationInclusion p t kill u - w)).mpr
      rw [map_sub, <- LinearMap.comp_apply, hd, hu, sub_self]
    next =>
      intro h
      refine Exists.elim h (fun u hu => ?_)
      rw [<- hu, map_smul, kill]

theorem hasFirstOrderLift_iff [Module.Projective A P] (onto : Function.Surjective p) :
    HasFirstOrderLift t M <->
      Exists fun d : LinearMap (RingHom.id A) (LinearMap.ker p) M =>
        d.comp (relationInclusion p t kill) = p := by
  constructor
  next => exact HasFirstOrderLift.relation_map p kill
  next => exact fun h => Exists.elim h (hasFirstOrderLift_of_relation_map p kill onto)

variable {R : Type u} [CommRing R] [Algebra A R]

/-- Reduction modulo a principal ideal, with no flatness condition. -/
def ReducesAt (t : A) (q : LinearMap (RingHom.id A) P L) : Prop :=
  Function.Surjective q /\
    forall x, q x = 0 <-> Exists fun y => HSMul.hSMul t y = x

theorem ReducesAt.killed {q : LinearMap (RingHom.id A) P L}
    (h : ReducesAt t q) (v : L) : HSMul.hSMul t v = 0 := by
  refine Exists.elim (h.1 v) (fun x hx => ?_)
  rw [<- hx, <- map_smul]
  exact (h.2 _).mpr (Exists.intro x rfl)

/-- Descend a map that vanishes on the multiples of t. -/
theorem ReducesAt.factor {q : LinearMap (RingHom.id A) P L}
    (h : ReducesAt t q) (kill : forall v : M, HSMul.hSMul t v = 0) :
    Exists fun g : LinearMap (RingHom.id A) L M => g.comp q = p := by
  have le : LinearMap.ker q <= LinearMap.ker p := by
    intro v hv
    refine Exists.elim ((h.2 _).mp hv) (fun x hx => ?_)
    apply LinearMap.mem_ker.mpr
    rw [<- hx, map_smul, kill]
  let z : {f : LinearMap (RingHom.id A) P M // LinearMap.ker q <= LinearMap.ker f} :=
    Subtype.mk p le
  let e : Equiv {f : LinearMap (RingHom.id A) P M // LinearMap.ker q <= LinearMap.ker f}
      (LinearMap (RingHom.id A) L M) := LinearMap.liftOfSurjective h.1
  exact Exists.intro (e z) (congrArg Subtype.val (e.symm_apply_apply z))

variable (R) (onto : Function.Surjective (algebraMap A R))

include onto in
private theorem quotient_action (ker : forall a, algebraMap A R a = 0 <-> Dvd.dvd t a)
    (kill : forall v : L, HSMul.hSMul t v = 0) :
    Exists fun _m : Module R L => IsScalarTower A R L := by
  let g := algebraMap A (Module.End A L)
  have le : RingHom.ker (algebraMap A R) <= RingHom.ker g := by
    intro a ha
    refine Exists.elim ((ker a).mp (RingHom.mem_ker.mp ha)) (fun b hb => ?_)
    apply RingHom.mem_ker.mpr
    apply LinearMap.ext
    intro v
    change HSMul.hSMul a v = 0
    rw [hb, mul_smul, kill]
  let f := (algebraMap A R).liftOfSurjective onto (Subtype.mk g le)
  let m := Module.compHom L f
  refine Exists.intro m (IsScalarTower.of_algebraMap_smul ?_)
  intro a v
  change f (algebraMap A R a) v = HSMul.hSMul a v
  unfold f
  rw [RingHom.liftOfSurjective_comp_apply]
  rfl

include onto in
/-- Construct the reduction and its quotient-ring module structure. -/
theorem exists_reduction (P : Type u) [AddCommGroup P] [Module A P]
    (ker : forall a, algebraMap A R a = 0 <-> Dvd.dvd t a) :
    Exists fun V : Type u => Exists fun _a : AddCommGroup V =>
    Exists fun _b : Module A V => Exists fun _c : Module R V =>
    Exists fun _d : IsScalarTower A R V =>
    Exists fun q : LinearMap (RingHom.id A) P V => ReducesAt t q := by
  let J := LinearMap.range (HSMul.hSMul t (LinearMap.id : Module.End A P))
  have h : ReducesAt t J.mkQ := by
    refine And.intro J.mkQ_surjective ?_
    intro v
    rw [<- LinearMap.mem_ker, Submodule.ker_mkQ]
    rfl
  refine Exists.elim (quotient_action R onto ker h.killed) (fun m tower => ?_)
  exact Exists.intro (HasQuotient.Quotient P J) (Exists.intro inferInstance
    (Exists.intro inferInstance (Exists.intro m
      (Exists.intro tower (Exists.intro J.mkQ h)))))

include onto in
/-- Projectivity passes to the reduced module. -/
theorem ReducesAt.projective [Module.Projective A P] [Module R L] [IsScalarTower A R L]
    {q : LinearMap (RingHom.id A) P L} (h : ReducesAt t q) (ht : algebraMap A R t = 0) :
    Module.Projective R L := by
  apply Module.Projective.of_lifting_property
  intro B C addB addC modB modC f g surj
  let : Module A B := Module.compHom B (algebraMap A R)
  let : Module A C := Module.compHom C (algebraMap A R)
  let : IsScalarTower A R B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower A R C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  refine Exists.elim (Module.projective_lifting_property (f.restrictScalars A)
    ((g.restrictScalars A).comp q) surj) (fun a ha => ?_)
  have zero (v : B) : HSMul.hSMul t v = 0 := by
    rw [<- IsScalarTower.algebraMap_smul R, ht, zero_smul]
  refine Exists.elim (h.factor a zero) (fun b hb => ?_)
  refine Exists.intro (LinearMap.extendScalarsOfSurjective onto b) ?_
  apply LinearMap.ext
  intro v
  refine Exists.elim (h.1 v) (fun x hx => ?_)
  rw [<- hx]
  change f (b (q x)) = g (q x)
  rw [<- LinearMap.comp_apply b, hb]
  exact DFunLike.congr_fun ha x

variable {F W : Type u} [AddCommGroup F] [Module A F] [Module R F] [IsScalarTower A R F]
  [AddCommGroup W] [Module A W] [Module R W] [IsScalarTower A R W]
  [Module R M] [IsScalarTower A R M]
  (g : LinearMap (RingHom.id A) P F) (h : LinearMap (RingHom.id A) (LinearMap.ker p) W)

/-- The maps of the reduced presentation. The equations specify all three
on representatives, including the connecting map from the special fiber. -/
structure ReducedMaps (t : A) (kill : forall v : M, HSMul.hSMul t v = 0) where
  /-- The surjection from the reduced generators. -/
  proj : LinearMap (RingHom.id R) F M
  /-- The map into the reduced relations induced by multiplication by t. -/
  inc : LinearMap (RingHom.id R) M W
  /-- The relation map with codomain the kernel of the reduced surjection. -/
  rel : LinearMap (RingHom.id R) W (LinearMap.ker proj)
  /-- The reduced surjection agrees with the original one on representatives. -/
  proj_eq : forall x, proj (g x) = p x
  /-- The image of a vector lifted to the presentation. -/
  inc_eq : forall x, inc (p x) = h (relationInclusion p t kill x)
  /-- A reduced relation maps to its reduction among the generators. -/
  rel_eq : forall v, (rel (h v)).val = g v.val

variable (surj : Function.Surjective p) (rg : ReducesAt t g) (rh : ReducesAt t h)

include surj rg rh onto in
theorem reducedMaps_nonempty : Nonempty (ReducedMaps p R g h t kill) := by
  refine Exists.elim (rg.factor p kill) (fun a ha => ?_)
  let q := LinearMap.extendScalarsOfSurjective onto a
  have qa (v : P) : q (g v) = p v := DFunLike.congr_fun ha v
  let j := h.comp (relationInclusion p t kill)
  have le : LinearMap.ker p <= LinearMap.ker j := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply (rh.2 _).mpr
    exact Exists.intro (Subtype.mk x hx) (Subtype.ext rfl)
  let z : {f : LinearMap (RingHom.id A) P W // LinearMap.ker p <= LinearMap.ker f} :=
    Subtype.mk j le
  let e : Equiv {f : LinearMap (RingHom.id A) P W // LinearMap.ker p <= LinearMap.ker f}
      (LinearMap (RingHom.id A) M W) := LinearMap.liftOfSurjective surj
  have he : (e z).comp p = j := congrArg Subtype.val (e.symm_apply_apply z)
  let b := LinearMap.extendScalarsOfSurjective onto (e z)
  refine Exists.elim (rh.factor (g.comp (LinearMap.ker p).subtype) rg.killed) (fun c hc => ?_)
  let r := LinearMap.extendScalarsOfSurjective onto c
  have rc (v : LinearMap.ker p) : r (h v) = g v.val := DFunLike.congr_fun hc v
  have hr (v : W) : Membership.mem (LinearMap.ker q) (r v) := by
    refine Exists.elim (rh.1 v) (fun u hu => ?_)
    rw [<- hu, rc, LinearMap.mem_ker, qa]
    exact u.property
  exact Nonempty.intro
    { proj := q
      inc := b
      rel := r.codRestrict (LinearMap.ker q) hr
      proj_eq := qa
      inc_eq := fun v => DFunLike.congr_fun he v
      rel_eq := rc }

namespace ReducedMaps

variable {R p g h kill} (D : ReducedMaps p R g h t kill)

section
omit [Algebra A R] [IsScalarTower A R F] [IsScalarTower A R W] [IsScalarTower A R M]

include surj in
theorem proj_surjective : Function.Surjective D.proj := by
  intro y
  refine Exists.elim (surj y) (fun x hx => ?_)
  exact Exists.intro (g x) ((D.proj_eq x).trans hx)

include surj rh in
theorem inc_injective (ann : forall x, HSMul.hSMul t x = 0 -> p x = 0) :
    Function.Injective D.inc := by
  rw [<- LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  refine Exists.elim (surj y) (fun x hx => ?_)
  rw [<- hx, D.inc_eq] at hy
  refine Exists.elim ((rh.2 _).mp hy) (fun w hw => ?_)
  have e : HSMul.hSMul t w.val = HSMul.hSMul t x := congrArg Subtype.val hw
  have r := ann (w.val - x) (by rw [smul_sub, e, sub_self])
  rw [map_sub, LinearMap.mem_ker.mp w.property, hx, zero_sub, neg_eq_zero] at r
  exact r

include rg in
theorem rel_surjective : Function.Surjective D.rel := by
  intro v
  refine Exists.elim (rg.1 v.val) (fun x hx => ?_)
  have z : p x = 0 := by
    rw [<- D.proj_eq, hx]
    exact v.property
  let w : LinearMap.ker p := Subtype.mk x z
  exact Exists.intro (h w) (Subtype.ext ((D.rel_eq w).trans hx))

include rg rh surj in
theorem exact_pair : Function.Exact D.inc D.rel := by
  intro v
  constructor
  next =>
    intro hv
    refine Exists.elim (rh.1 v) (fun w hw => ?_)
    have z : g w.val = 0 := by
      rw [<- D.rel_eq, hw, hv]
      rfl
    refine Exists.elim ((rg.2 _).mp z) (fun x hx => ?_)
    refine Exists.intro (p x) ?_
    have e : relationInclusion p t kill x = w := Subtype.ext hx
    rw [D.inc_eq, e, hw]
  next =>
    intro hv
    refine Exists.elim hv (fun m hm => ?_)
    refine Exists.elim (surj m) (fun x hx => ?_)
    rw [<- hm, <- hx, D.inc_eq]
    apply Subtype.ext
    rw [D.rel_eq]
    exact (rg.2 _).mpr (Exists.intro x rfl)

end

omit [IsScalarTower A R F] in
include surj rh in
theorem retract_iff [Module.Projective A P] (onto : Function.Surjective (algebraMap A R)) :
    (Exists fun r : LinearMap (RingHom.id R) W M => r.comp D.inc = LinearMap.id) <->
      HasFirstOrderLift t M := by
  rw [hasFirstOrderLift_iff p kill surj]
  constructor
  next =>
    intro e
    refine Exists.elim e (fun r hr => ?_)
    refine Exists.intro ((r.restrictScalars A).comp h) ?_
    apply LinearMap.ext
    intro x
    change r (h (relationInclusion p t kill x)) = p x
    rw [<- D.inc_eq]
    exact DFunLike.congr_fun hr (p x)
  next =>
    intro e
    refine Exists.elim e (fun d hd => ?_)
    refine Exists.elim (rh.factor d kill) (fun f hf => ?_)
    refine Exists.intro (LinearMap.extendScalarsOfSurjective onto f) ?_
    apply LinearMap.ext
    intro v
    refine Exists.elim (surj v) (fun x hx => ?_)
    rw [<- hx, LinearMap.comp_apply, D.inc_eq, LinearMap.extendScalarsOfSurjective_apply]
    change f (h (relationInclusion p t kill x)) = p x
    rw [<- LinearMap.comp_apply, hf, <- LinearMap.comp_apply, hd]

end ReducedMaps

section Presentation

variable (M)

/-- A projective presentation and the reductions of its generators and
relations. The condition on the annihilator ensures the left injection. -/
structure FirstOrderPresentation (t : A) where
  /-- The projective module of generators over A. -/
  P : Type u
  /-- Addition on the generators. -/
  [addP : AddCommGroup P]
  /-- The action of A on the generators. -/
  [modP : Module A P]
  /-- Maps out of P lift through surjections. -/
  [projective : Module.Projective A P]
  /-- The original presentation map. -/
  p : LinearMap (RingHom.id A) P M
  /-- The chosen generators span M. -/
  surj : Function.Surjective p
  /-- Elements of P killed by t have zero image in M. -/
  ann : forall x, HSMul.hSMul t x = 0 -> p x = 0
  /-- Reduction of the generators modulo t. -/
  F : Type u
  /-- Addition on the reduced generators. -/
  [addF : AddCommGroup F]
  /-- The original action on the reduced generators. -/
  [modF : Module A F]
  /-- The quotient ring action on the reduced generators. -/
  [redF : Module R F]
  /-- Compatibility of the two actions on F. -/
  [towerF : IsScalarTower A R F]
  /-- Reduction of the module of relations modulo t. -/
  W : Type u
  /-- Addition on the reduced relations. -/
  [addW : AddCommGroup W]
  /-- The original action on the reduced relations. -/
  [modW : Module A W]
  /-- The quotient ring action on the reduced relations. -/
  [redW : Module R W]
  /-- Compatibility of the two actions on W. -/
  [towerW : IsScalarTower A R W]
  /-- Reduction map on generators. -/
  g : LinearMap (RingHom.id A) P F
  /-- Reduction map on relations. -/
  h : LinearMap (RingHom.id A) (LinearMap.ker p) W
  /-- The kernel of g consists of multiples of t. -/
  rg : ReducesAt t g
  /-- The kernel of h consists of multiples of t within the relations. -/
  rh : ReducesAt t h
  /-- The parameter acts by zero on the target. -/
  killed : forall v : M, HSMul.hSMul t v = 0
  /-- The three maps used to form the two-extension. -/
  maps : ReducedMaps p R g h t killed

include onto in
/-- Free generators give such a presentation for every module over
the quotient, even without a finiteness assumption. -/
theorem firstOrderPresentation_nonempty
    (ker : forall a, algebraMap A R a = 0 <-> Dvd.dvd t a)
    (ann : forall a, t * a = 0 -> algebraMap A R a = 0) :
    Nonempty (FirstOrderPresentation M R t) := by
  let P := Finsupp M A
  let p : LinearMap (RingHom.id A) P M := Finsupp.linearCombination A id
  have ep : Function.Surjective p := Finsupp.linearCombination_id_surjective A M
  have zero (v : M) : HSMul.hSMul t v = 0 := by
    rw [<- IsScalarTower.algebraMap_smul R, (ker t).mpr (dvd_refl t), zero_smul]
  have ha (x : P) (hx : HSMul.hSMul t x = 0) : p x = 0 := by
    rw [show p = Finsupp.linearCombination A (id : M -> M) from rfl,
      Finsupp.linearCombination_apply]
    apply Finset.sum_eq_zero
    intro v _
    have e : t * x v = 0 := DFunLike.congr_fun hx v
    change HSMul.hSMul (x v) v = 0
    rw [<- IsScalarTower.algebraMap_smul R, ann _ e, zero_smul]
  refine Exists.elim (exists_reduction R onto P ker) (fun F a =>
    Exists.elim a (fun addF b => Exists.elim b (fun modF c =>
    Exists.elim c (fun redF d => Exists.elim d (fun towerF e =>
    Exists.elim e (fun g rg => ?_))))))
  refine Exists.elim (exists_reduction R onto (LinearMap.ker p) ker) (fun W a =>
    Exists.elim a (fun addW b => Exists.elim b (fun modW c =>
    Exists.elim c (fun redW d => Exists.elim d (fun towerW e =>
    Exists.elim e (fun h rh => ?_))))))
  refine Nonempty.elim (reducedMaps_nonempty p zero R onto g h ep rg rh) (fun maps => ?_)
  exact Nonempty.intro
    { P := P, p := p, surj := ep, ann := ha, F := F, W := W
      g := g, h := h, rg := rg, rh := rh, killed := zero, maps := maps }

end Presentation

end Module
end
