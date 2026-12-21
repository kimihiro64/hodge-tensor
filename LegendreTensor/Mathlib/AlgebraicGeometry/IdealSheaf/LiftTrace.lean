/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.AlgebraicGeometry.IdealSheaf.IdealSheafLift

/-!
# Traces on first-order module lifts

The trace of the action of the ideal, divided by the parameter in the
lift, produces a compatible family of scalar maps on the ideal. We work
with finite projective presentations on the reduction. The presentations
can have different sizes on different affine opens.
-/

set_option autoImplicit false
noncomputable section
universe u

namespace Module
variable {B C : Type u} [CommRing B] [CommRing C]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module B M] [Module C N]

/-- A finite expression for the identity on a projective module.
The generators need not be independent. -/
structure TraceFrame (B M : Type u) [CommRing B] [AddCommGroup M] [Module B M] where
  /-- Size of the presentation. -/
  size : Nat
  /-- Generators. -/
  vec : Fin size -> M
  /-- Coefficient maps. -/
  dual : Fin size -> Dual B M
  /-- The sum of the rank-one maps is the identity. -/
  total (x : M) : (Finset.univ.sum fun i => HSMul.hSMul (dual i x) (vec i)) = x

namespace TraceFrame
variable (P : TraceFrame B M)

/-- Contract the endomorphism against a decomposition of the identity. -/
def read (a : End B M) : B :=
  Finset.univ.sum fun i => P.dual i (a (P.vec i))

theorem independent (Q : TraceFrame B M) (a : End B M) : P.read a = Q.read a := by
  have expand (F G : TraceFrame B M) : F.read a =
      Finset.univ.sum fun i => Finset.univ.sum fun j =>
        G.dual j (a (F.vec i)) * F.dual i (G.vec j) := by
    unfold read
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Eq.trans (congrArg (F.dual i) (G.total (a (F.vec i))).symm) ?_
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [expand P Q, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Eq.trans ?_ (congrArg (fun z => Q.dual j (a z)) (P.total (Q.vec j)))
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

variable [Algebra B C] [Module B N] [IsScalarTower B C N]
    {g : LinearMap (RingHom.id B) M N} (hg : IsBaseChange C g)

/-- Extend the two halves of a frame by scalar extension. -/
def extend (hg : IsBaseChange C g) : TraceFrame C N where
  size := P.size
  vec i := g (P.vec i)
  dual i := hg.lift ((Algebra.linearMap B C).comp (P.dual i))
  total := by
    intro y
    refine hg.inductionOn y ?_ ?_ ?_
    next =>
      intro m
      simp only [IsBaseChange.lift_eq, LinearMap.comp_apply, Algebra.linearMap_apply,
        IsScalarTower.algebraMap_smul, <- map_smul, <- map_sum, P.total]
    next =>
      intro c z hz
      simp only [map_smul, smul_eq_mul, mul_smul, <- Finset.smul_sum, hz]
    next =>
      intro v w hv hw
      simp only [map_add, add_smul, Finset.sum_add_distrib, hv, hw]

include hg in
theorem read_eq (Q : TraceFrame C N) (a : End B M) (b : End C N)
    (compat : forall m, b (g m) = g (a m)) : Q.read b = algebraMap B C (P.read a) := by
  rw [Q.independent (P.extend hg)]
  simp only [read, extend, compat, IsBaseChange.lift_eq, LinearMap.comp_apply,
    Algebra.linearMap_apply, map_sum]
  rfl

/-- A frame over a field computes the dimension on the identity. -/
theorem read_id_field {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
    (F : TraceFrame K V) : F.read LinearMap.id = (finrank K V : K) := by
  let p := Fintype.linearCombination K F.vec
  have onto : Function.Surjective p := by
    intro x
    refine Exists.intro (fun i => F.dual i x) ?_
    rw [show p = Fintype.linearCombination K F.vec from rfl,
      Fintype.linearCombination_apply]
    exact F.total x
  let := Module.Finite.of_surjective p onto
  let b := Module.finBasis K V
  let G : TraceFrame K V :=
    { size := finrank K V
      vec := b
      dual := b.coord
      total := fun x => b.sum_repr x }
  rw [F.independent G]
  simp [read, G, Module.Basis.coord_apply]

theorem read_id_fiber (K : Type u) [Field K] [Algebra B K] :
    algebraMap B K (P.read LinearMap.id) =
      (finrank K (TensorProduct B K M) : K) := by
  let g := TensorProduct.mk B K M 1
  have hg : IsBaseChange K g :=
    IsBaseChange.of_equiv (LinearEquiv.refl K (TensorProduct B K M)) (fun _ => rfl)
  rw [<- P.read_eq hg (P.extend hg) LinearMap.id LinearMap.id (fun _ => rfl)]
  exact read_id_field _

/-- Exact criterion for normalization, including positive characteristic. -/
theorem unit_iff_fibers :
    IsUnit (P.read LinearMap.id) <->
      forall (J : Ideal B) (_hJ : J.IsMaximal),
        let := Ideal.Quotient.field J
        Not ((finrank (HasQuotient.Quotient B J)
          (TensorProduct B (HasQuotient.Quotient B J) M) : HasQuotient.Quotient B J) = 0) := by
  constructor
  next =>
    intro unit J hJ
    let := Ideal.Quotient.field J
    rw [<- P.read_id_fiber]
    exact (unit.map (algebraMap B (HasQuotient.Quotient B J))).ne_zero
  next =>
    intro live
    rw [<- Ideal.span_singleton_eq_top]
    by_contra h
    refine Exists.elim (Ideal.exists_le_maximal _ h) (fun J hJ => ?_)
    let := hJ.1
    let := Ideal.Quotient.field J
    apply live J hJ.1
    rw [<- P.read_id_fiber]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.2 (Ideal.subset_span (Set.mem_singleton _)))

end TraceFrame
end Module

namespace Ideal
variable {A : Type u} [CommRing A] {I : Ideal A} {t : A}

/-- A lifted module with a finite dual frame on its reduction. -/
structure FramedLift (I : Ideal A) (t : A) where
  /-- Module on the thickening. -/
  L : ModuleCat A
  /-- Reduction, a module over the quotient by the prescribed ideal. -/
  M : ModuleCat (HasQuotient.Quotient A I)
  /-- The action of the ambient ring on the reduction. -/
  [act : Module A M]
  /-- The ambient action factors through the quotient. -/
  [tower : IsScalarTower A (HasQuotient.Quotient A I) M]
  /-- Reduction map. -/
  q : LinearMap (RingHom.id A) L M
  /-- The image and kernel of multiplication by the parameter agree. -/
  red : Module.IsFirstOrderReduction t q
  /-- Generators and dual coordinates for the reduction. -/
  frame : Module.TraceFrame (HasQuotient.Quotient A I) M

namespace FramedLift
attribute [local instance] act tower

variable (P : I.FramedLift t)

private theorem kill (x : I) (v : P.L) : P.q (HSMul.hSMul x.val v) = 0 := by
  have e : algebraMap A (HasQuotient.Quotient A I) x.val = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr x.property
  rw [map_smul, <- IsScalarTower.algebraMap_smul (HasQuotient.Quotient A I), e, zero_smul]

private theorem divide (x : I) (v : P.L) :
    Exists fun w : P.L => HSMul.hSMul t w = HSMul.hSMul x.val v :=
  (P.red.2.2 _).mp (P.kill x v)

private theorem unique (x : I) (v v' w w' : P.L) (h : P.q v = P.q v')
    (e : HSMul.hSMul t w = HSMul.hSMul x.val v)
    (e' : HSMul.hSMul t w' = HSMul.hSMul x.val v') : P.q w = P.q w' := by
  have z : P.q (v - v') = 0 := by rw [map_sub, h, sub_self]
  refine Exists.elim ((P.red.2.2 _).mp z) (fun y hy => ?_)
  apply sub_eq_zero.mp
  rw [<- map_sub, P.red.2.1, smul_sub, e, e', <- smul_sub, <- hy, smul_comm]
  exact (P.red.2.1 _).mp (P.kill x y)

private def value (x : I) (m : P.M) : P.M :=
  P.q (P.divide x (P.red.1 m).choose).choose

private theorem value_eq (x : I) (v w : P.L)
    (e : HSMul.hSMul t w = HSMul.hSMul x.val v) : P.value x (P.q v) = P.q w :=
  P.unique x _ v _ w (P.red.1 (P.q v)).choose_spec (P.divide x _).choose_spec e

/-- The action of x on the lift has image in tL. Divide by t and
reduce to obtain an endomorphism of the reduction. -/
def action (x : I) : Module.End (HasQuotient.Quotient A I) P.M where
  toFun := P.value x
  map_add' := by
    intro a b
    refine Exists.elim (P.red.1 a) (fun v hv => Exists.elim (P.red.1 b) (fun u hu => ?_))
    refine Exists.elim (P.divide x v) (fun y hy => Exists.elim (P.divide x u) (fun z hz => ?_))
    rw [<- hv, <- hu, <- map_add, P.value_eq x v y hy, P.value_eq x u z hz, <- map_add]
    apply P.value_eq
    rw [smul_add, smul_add, hy, hz]
  map_smul' := by
    intro b a
    refine Exists.elim (Ideal.Quotient.mk_surjective b) (fun r hr => ?_)
    refine Exists.elim (P.red.1 a) (fun v hv => Exists.elim (P.divide x v) (fun y hy => ?_))
    change algebraMap A (HasQuotient.Quotient A I) r = b at hr
    rw [RingHom.id_apply, <- hv, <- hr, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul, <- map_smul, P.value_eq x v y hy, <- map_smul]
    apply P.value_eq
    rw [smul_comm t r, hy, smul_comm r x.val]

theorem action_eq (x : I) (v w : P.L) (e : HSMul.hSMul t w = HSMul.hSMul x.val v) :
    P.action x (P.q v) = P.q w :=
  P.value_eq x v w e

theorem action_add (x y : I) (m : P.M) :
    P.action (x + y) m = P.action x m + P.action y m := by
  refine Exists.elim (P.red.1 m) (fun v hv => ?_)
  refine Exists.elim (P.divide x v) (fun b hb => Exists.elim (P.divide y v) (fun c hc => ?_))
  rw [<- hv, P.action_eq x v b hb, P.action_eq y v c hc, <- map_add]
  apply P.action_eq
  change HSMul.hSMul t (b + c) = HSMul.hSMul (x.val + y.val) v
  rw [smul_add, hb, hc, add_smul]

theorem action_smul (r : A) (x : I) (m : P.M) :
    P.action (HSMul.hSMul r x) m =
      HSMul.hSMul (Ideal.Quotient.mk I r) (P.action x m) := by
  refine Exists.elim (P.red.1 m) (fun v hv => Exists.elim (P.divide x v) (fun b hb => ?_))
  rw [<- hv, P.action_eq x v b hb, <- Ideal.Quotient.algebraMap_eq,
    IsScalarTower.algebraMap_smul, <- map_smul]
  apply P.action_eq
  change HSMul.hSMul t (HSMul.hSMul r b) = HSMul.hSMul (r * x.val) v
  rw [smul_comm, hb, mul_smul]

/-- The unnormalized trace on the ideal. -/
def traceMap : LinearMap (RingHom.id A) I (HasQuotient.Quotient A I) where
  toFun x := P.frame.read (P.action x)
  map_add' := by
    intro x y
    simp only [Module.TraceFrame.read, action_add, map_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [Module.TraceFrame.read, action_smul, map_smul, RingHom.id_apply,
      smul_eq_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Finset.mul_sum]

theorem traceMap_parameter (ht : Membership.mem I t) :
    P.traceMap (Subtype.mk t ht) = P.frame.read LinearMap.id := by
  have eq : P.action (Subtype.mk t ht) = LinearMap.id := by
    apply LinearMap.ext
    intro m
    refine Exists.elim (P.red.1 m) (fun v hv => ?_)
    rw [<- hv]
    exact P.action_eq _ v v rfl
  change P.frame.read _ = _
  rw [eq]

variable {C : Type u} [CommRing C] {J : Ideal C} {s : C} (Q : J.FramedLift s)
    (f : RingHom A C) (hf : I <= J.comap f)

/-- An ambient restriction of the lifts inducing base change on the
reductions. No compatibility of the chosen frames is imposed. -/
def Restricts (hf : I <= J.comap f) : Prop :=
  let := (Ideal.quotientMap J f hf).toAlgebra
  let : Module (HasQuotient.Quotient A I) Q.M :=
    Module.compHom Q.M (Ideal.quotientMap J f hf)
  let : IsScalarTower (HasQuotient.Quotient A I) (HasQuotient.Quotient C J) Q.M :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  Exists fun g : LinearMap (RingHom.id (HasQuotient.Quotient A I)) P.M Q.M =>
    IsBaseChange (HasQuotient.Quotient C J) g /\
    Exists fun r : LinearMap f P.L Q.L => forall v, Q.q (r v) = g (P.q v)

theorem traceMap_restrict (param : f t = s) (h : P.Restricts Q f hf) (x : I) :
    Q.traceMap (Subtype.mk _ (hf x.property)) = Ideal.quotientMap J f hf (P.traceMap x) := by
  let := (Ideal.quotientMap J f hf).toAlgebra
  let : Module (HasQuotient.Quotient A I) Q.M :=
    Module.compHom Q.M (Ideal.quotientMap J f hf)
  let : IsScalarTower (HasQuotient.Quotient A I) (HasQuotient.Quotient C J) Q.M :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine Exists.elim h (fun g hg => Exists.elim hg.2 (fun r hr => ?_))
  refine P.frame.read_eq hg.1 Q.frame (P.action x)
    (Q.action (Subtype.mk _ (hf x.property))) ?_
  intro m
  refine Exists.elim (P.red.1 m) (fun v hv => Exists.elim (P.divide x v) (fun w hw => ?_))
  rw [<- hv, P.action_eq x v w hw, <- hr, <- hr]
  apply Q.action_eq
  change HSMul.hSMul s (r w) = HSMul.hSMul (f x.val) (r v)
  refine Eq.trans (congrArg (fun a : C => HSMul.hSMul a (r w)) param.symm) ?_
  exact (r.map_smul' t w).symm.trans ((congrArg r hw).trans (r.map_smul' _ _))

end FramedLift

namespace IsIdealLift

variable {J : Ideal A} (h : I.IsIdealLift t J)

/-- The reduction on quotients associated with a lifted ideal. -/
def reduction (h : I.IsIdealLift t J) :
    LinearMap (RingHom.id A) (HasQuotient.Quotient A J) (HasQuotient.Quotient A I) :=
  J.liftQ (Algebra.linearMap A (HasQuotient.Quotient A I))
    (show J <= LinearMap.ker (Algebra.linearMap A (HasQuotient.Quotient A I)) from
      fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (h.le hx))

theorem reduction_firstOrder : Module.IsFirstOrderReduction t h.reduction := by
  have eq (x : A) : h.reduction (J.mkQ x) = 0 <-> Membership.mem I x :=
    Ideal.Quotient.eq_zero_iff_mem
  refine And.intro ?_ (And.intro ?_ ?_)
  next =>
    intro v
    refine Exists.elim (Ideal.Quotient.mk_surjective v) (fun x hx => ?_)
    exact Exists.intro (J.mkQ x) hx
  next =>
    intro v
    refine Exists.elim (J.mkQ_surjective v) (fun x hx => ?_)
    rw [<- hx, eq, <- map_smul, <- LinearMap.mem_ker, Submodule.ker_mkQ]
    exact (h.2 x).symm
  next =>
    intro v
    constructor
    next =>
      intro hv
      refine Exists.elim (J.mkQ_surjective v) (fun x hx => ?_)
      rw [<- hx, eq, <- h.1, Ideal.add_eq_sup, Submodule.mem_sup] at hv
      refine Exists.elim hv (fun a ha => Exists.elim ha.2 (fun b hb => ?_))
      refine Exists.elim (Ideal.mem_span_singleton.mp hb.1) (fun c hc => ?_)
      refine Exists.intro (J.mkQ c) ?_
      have z : J.mkQ a = 0 := by rw [<- LinearMap.mem_ker, Submodule.ker_mkQ]; exact ha.1
      rw [<- hx, <- hb.2, hc, map_add, z, zero_add, <- map_smul]
      rfl
    next =>
      intro hv
      refine Exists.elim hv (fun y hy => ?_)
      have ht : Membership.mem I t := by
        rw [<- h.1]
        exact (show Ideal.span ({t} : Set A) <= J + Ideal.span ({t} : Set A) from
          by rw [Ideal.add_eq_sup]; exact le_sup_right)
          (Ideal.subset_span (Set.mem_singleton _))
      rw [<- hy, map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr ht, zero_mul]

/-- The rank-one module on a closed lift. -/
def toFramedLift (h : I.IsIdealLift t J) : I.FramedLift t where
  L := ModuleCat.of A (HasQuotient.Quotient A J)
  M := ModuleCat.of (HasQuotient.Quotient A I) (HasQuotient.Quotient A I)
  act := inferInstanceAs (Module A (HasQuotient.Quotient A I))
  tower := inferInstanceAs (IsScalarTower A (HasQuotient.Quotient A I) (HasQuotient.Quotient A I))
  q := h.reduction
  red := h.reduction_firstOrder
  frame :=
    { size := 1
      vec := fun _ => (1 : HasQuotient.Quotient A I)
      dual := fun _ => LinearMap.id
      total := by
        intro x
        change (Finset.univ.sum fun _ : Fin 1 => (x : HasQuotient.Quotient A I) * 1) = x
        simp }

theorem trace_one : h.toFramedLift.frame.read LinearMap.id = 1 := by
  change (Finset.univ.sum fun _ : Fin 1 => (1 : HasQuotient.Quotient A I)) = 1
  simp

theorem restrict {C : Type u} [CommRing C] {K L : Ideal C} {s : C} (k : K.IsIdealLift s L)
    (f : RingHom A C) (hI : I <= K.comap f) (hJ : J <= L.comap f) :
    h.toFramedLift.Restricts k.toFramedLift f hI := by
  let B := HasQuotient.Quotient A I
  let D := HasQuotient.Quotient C K
  let := (Ideal.quotientMap K f hI).toAlgebra
  let r : LinearMap f (HasQuotient.Quotient A J) (HasQuotient.Quotient C L) :=
    { toFun := Ideal.quotientMap L f hJ
      map_add' := map_add _
      map_smul' := by
        intro a x
        rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.algebraMap_eq, map_mul, Ideal.quotientMap_mk] }
  refine Exists.intro (Algebra.linearMap B D) (And.intro (IsBaseChange.linearMap B D)
    (Exists.intro r ?_))
  intro v
  refine Exists.elim (J.mkQ_surjective v) (fun a ha => ?_)
  rw [<- ha]
  rfl

end IsIdealLift

end Ideal

namespace AlgebraicGeometry.Scheme.IdealSheafData
open CategoryTheory

variable {X : Scheme.{u}} (I : X.IdealSheafData)
    (s : X.presheaf.obj (Opposite.op (Top.top : X.Opens)))
    (hs : forall U, Membership.mem (I.ideal U) (affineValue s U))

/-- On a basic open the lifted module restricts and its reduction
is the scalar extension of the reduction on the original affine. -/
def ChartRestrictions
    (P : forall U, (I.ideal U).FramedLift (affineValue s U)) : Prop :=
  forall (U : X.affineOpens) (f : X.presheaf.obj (Opposite.op U.val)),
    (P U).Restricts (P (X.affineBasicOpen f))
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
      (Ideal.map_le_iff_le_comap.mp (I.map_ideal_basicOpen U f).le)

include hs in
/-- Construct a single scalar lift by tracing the actions of the
ideal on first-order module lifts and normalizing their traces. -/
theorem closed_of_unit_trace
    (P : forall U, (I.ideal U).FramedLift (affineValue s U))
    (compatible : I.ChartRestrictions s P)
    (unit : forall U, IsUnit ((P U).frame.read LinearMap.id)) :
    I.HasClosedLift s := by
  have live (U) : IsUnit ((P U).traceMap (Subtype.mk _ (hs U))) := by
    rw [Ideal.FramedLift.traceMap_parameter]
    exact unit U
  let a (U) := (live U).unit.inv
  have ha (U) : a U * (P U).traceMap (Subtype.mk _ (hs U)) = 1 :=
    (live U).unit.inv_val
  let d : I.ReadingFamily := fun U => HSMul.hSMul (a U) (P U).traceMap
  have one : I.Normalized s hs d := fun U => ha U
  rw [<- I.globalClass_zero_iff s hs, globalClass, QuotientAddGroup.eq_zero_iff]
  suffices ok : I.differences d = 0 from
    Exists.intro (Subtype.mk d ok) (funext one)
  funext U f y
  let V := X.affineBasicOpen f
  let r : RingHom (X.presheaf.obj (Opposite.op U.val)) (X.presheaf.obj (Opposite.op V.val)) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
  have h : I.ideal U <= (I.ideal V).comap r :=
    Ideal.map_le_iff_le_comap.mp (I.map_ideal_basicOpen U f).le
  let k := Ideal.quotientMap (I.ideal V) r h
  have param : r (affineValue s U) = affineValue s V := by
    unfold affineValue
    change ((X.presheaf.map _).hom.comp (X.presheaf.map _).hom) s = _
    rw [<- CommRingCat.hom_comp, <- Functor.map_comp]
    rfl
  have tr (w : I.ideal U) : (P V).traceMap (Subtype.mk (r w.val) (h w.property)) =
      k ((P U).traceMap w) :=
    (P U).traceMap_restrict (P V) r h param (compatible U f) w
  have eq : a V = k (a U) := by
    apply (live V).mul_right_cancel
    let x : I.ideal U := Subtype.mk _ (hs U)
    have ex : (Subtype.mk _ (h x.property) : I.ideal V) = Subtype.mk _ (hs V) :=
      Subtype.ext param
    have e := tr x
    rw [ex] at e
    rw [ha V, e, <- map_mul]
    exact ((congrArg k (ha U)).trans (map_one k)).symm
  change a V * (P V).traceMap (Subtype.mk _ (h y.property)) - k (a U * (P U).traceMap y) = 0
  rw [eq, tr y, map_mul, sub_self]

include hs in
/-- A closed lift exists exactly when there are module lifts with
projective reductions, preserved by base change on basic opens, of
nonzero rank in every residue field. Here the rank is cast into the
field, so the assertion also specifies the characteristic constraint. -/
theorem closed_iff_projective_lifts :
    I.HasClosedLift s <->
      Exists fun P : forall U, (I.ideal U).FramedLift (affineValue s U) =>
        I.ChartRestrictions s P /\
        forall (U : X.affineOpens) (J : Ideal (HasQuotient.Quotient _ (I.ideal U)))
            (_hJ : J.IsMaximal),
          let := Ideal.Quotient.field J
          Not ((Module.finrank (HasQuotient.Quotient _ J)
            (TensorProduct (HasQuotient.Quotient _ (I.ideal U))
              (HasQuotient.Quotient _ J) (P U).M) : HasQuotient.Quotient _ J) = 0) := by
  constructor
  next =>
    intro h
    refine Exists.elim h (fun Y hY => Exists.elim hY (fun j hj => ?_))
    refine Exists.intro (fun U => (hj.2 U).toFramedLift) (And.intro ?_ ?_)
    next =>
      intro U f
      exact (hj.2 U).restrict (hj.2 (X.affineBasicOpen f)) _ _
        (Ideal.map_le_iff_le_comap.mp (j.ker.map_ideal_basicOpen U f).le)
    next =>
      intro U
      apply (hj.2 U).toFramedLift.frame.unit_iff_fibers.mp
      rw [Ideal.IsIdealLift.trace_one]
      exact isUnit_one
  next =>
    intro h
    refine Exists.elim h (fun P hP => ?_)
    exact I.closed_of_unit_trace s hs P hP.1 fun U =>
      (P U).frame.unit_iff_fibers.mpr (hP.2 U)

end AlgebraicGeometry.Scheme.IdealSheafData
end
