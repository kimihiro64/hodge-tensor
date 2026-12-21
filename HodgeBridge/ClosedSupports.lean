/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CommonLifts
import SupportDescent

/-!
# Simultaneous avoidance of closed algebraic supports

Global vanishing below twice the codimension supplies the entire range
of inclusion maps needed by the closed-set induction.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4500 in
/-- The supported group of the closure of a point vanishes in every
degree strictly below twice its codimension. -/
theorem component_lower_vanishing (x : X.left) {p : Nat}
    (hx : Order.coheight x = p) (n : Nat) (hn : n < 2*p) :
    Subsingleton (SupportedClass X (cycleComponentAnalyticClosedSupport X x) n) := by
  let T := TopCat.of (ComplexPoint X)
  let Z := cycleComponentAnalyticClosedSupport X x
  let U := cycleComponentSmoothSupportAmbientOpen X x
  let B := cycleComponentSingularAnalyticClosedFiltration X x 0
  let e := rationalSupportAddEquivSupportedInjectiveHomology X Z n
  let b := rationalSupportAddEquivSupportedInjectiveHomology X B n
  have low : Subsingleton (SupportedClass X B n) :=
    AddCommGrpCat.subsingleton_of_isZero
      (cycleComponentSingularBoundaryRelH_isZero_of_lt X x hx n (by omega))
  have van := b.symm.injective.subsingleton
  have z := TopCat.Sheaf.nestedSupportRestriction_middle_homology_isZero T
    (cycleComponentSupportComplement_le_smoothAmbientOpen X x)
    (ambientRationalInjectiveComplex X) (fun _ => TopCat.Sheaf.injective_isFlasque _ _)
    (n : Int) (@AddCommGrpCat.isZero_of_subsingleton _ van) (by
      apply TopCat.Sheaf.sectionCohomology_isZero_of_cofinal_lower_vanishing T
        (complexSupportInjectiveComplex X Z) U 0 (n : Int)
      next =>
        intro j
        exact TopCat.Sheaf.sheafSectionsSupportedOutside_isFlasque T Z.compl
          ((ambientRationalInjectiveComplex X).X j)
      next =>
        intro j hj
        exact cycleComponentSmoothSupport_exists_supportedInjectiveSection_vanishing
          X x hx j (by omega))
  have zv := AddCommGrpCat.subsingleton_of_isZero z
  constructor
  intro c d
  exact e.injective (zv.elim _ _)

set_option maxHeartbeats 1400000 in
theorem component_relative_vanishing (x : X.left) {p : Nat}
    (hx : Order.coheight x = p) (n : Nat) (hn : n < 2*p) :
    Subsingleton (RelativeHomology Rat
      (supportPair X (cycleComponentAnalyticClosedSupport X x)) n) := by
  let Z := cycleComponentAnalyticClosedSupport X x
  have vanish := component_lower_vanishing X x hx n hn
  constructor
  intro a b
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff Rat _).mp
  intro f
  refine Exists.elim ((supportedFunctional X Z n).surjective f) (fun c hc => ?_)
  rw [<- hc, vanish.elim c 0, map_zero]
  rfl

/-- Algebraic closed support pulled back to the complex points. -/
def analyticSupport (Z : Closeds X.left) : Closeds (ComplexPoint X) :=
  Closeds.mk _ (isClosed_complexPoint_underlying_preimage X Z)

/-- The complement, as an open subset of the same ambient top open
used by the relative pairing in the cycle class definition. -/
def outside (Z : Closeds X.left) : Opens (TopCat.of (ComplexPoint X)) :=
  Min.min Top.top (analyticSupport X Z).compl

/-- Every point of the support has codimension at least p. -/
def codimAtLeast (p : Nat) (Z : Closeds X.left) : Prop :=
  forall y, Membership.mem (Z : Set X.left) y -> (p : ENat) <= Order.coheight y

private theorem outside_bot : outside X Bot.bot = Top.top := by
  ext z
  change (True /\ Not False) <-> True
  simp

private theorem outside_sup (A B : Closeds X.left) :
    outside X (Max.max A B) = Min.min (outside X A) (outside X B) := by
  ext z
  let x := Point.underlying (X := X) z
  change (True /\ Not (Membership.mem (A : Set X.left) x \/ Membership.mem (B : Set X.left) x))
    <-> (True /\ Not (Membership.mem (A : Set X.left) x)) /\
      (True /\ Not (Membership.mem (B : Set X.left) x))
  simp

private theorem outside_inf (A B : Closeds X.left) :
    outside X (Min.min A B) = Max.max (outside X A) (outside X B) := by
  ext z
  let x := Point.underlying (X := X) z
  change (True /\ Not (Membership.mem (A : Set X.left) x /\ Membership.mem (B : Set X.left) x))
    <-> (True /\ Not (Membership.mem (A : Set X.left) x)) \/
      (True /\ Not (Membership.mem (B : Set X.left) x))
  tauto

omit [IsProjective X.hom] in
private theorem finite_codimension (x : X.left) :
    Exists fun p : Nat => Order.coheight x = p := by
  refine Exists.elim (Smooth.exists_smoothOfRelativeDimension X.hom) (fun d hd => ?_)
  have h := SmoothOfRelativeDimension.coheight_le_complex (f := X.hom) (d := d) x
  have fin : Not (Order.coheight x = Top.top) :=
    ne_of_lt (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top d)))
  exact Exists.intro _ (ENat.natCast_toNat fin).symm

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
private theorem deeper (q : Nat) (x y : X.left) (hx : (q : ENat) <= Order.coheight x)
    (hy : Membership.mem (closure ({x} : Set X.left)) y) (ne : Not (y = x)) :
    ((q+1 : Nat) : ENat) <= Order.coheight y := by
  have h : y < x := by
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
      (specializes_iff_mem_closure.mpr hy)) ?_
    intro eq
    have same := (Scheme.le_iff_specializes.mp eq).antisymm (specializes_iff_mem_closure.mpr hy)
    exact ne same.eq
  rw [Nat.cast_add, Nat.cast_one]
  exact (add_le_add_left hx 1).trans (Order.coheight_add_one_le h)

private theorem component_range (x : X.left) {m : Nat} (hx : Order.coheight x = m)
    (q : Nat) (le : q <= m) :
    homologyRange (X := TopCat.of (ComplexPoint X)) (2*q)
      (Min.min Top.top (cycleComponentAnalyticClosedSupport X x).compl) := by
  apply homologyRange_of_relative
  intro n hn
  exact component_relative_vanishing X x hx n (by omega)

variable (p : Nat)

/-- The class lifts from the complement of each whole closed support
of codimension at least p. -/
def avoidsClosed (b : PeriodDomain X p) : Prop :=
  forall Z, codimAtLeast X p Z -> representedIn (2*p) (outside X Z) Top.top b

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4500 in
theorem avoidsClosed_of_lifts (b : PeriodDomain X p) (lift : liftsEverywhere X p b) :
    avoidsClosed X p b := by
  let := isNoetherian_of_isProjective X
  intro Z hz
  refine simultaneous_lift (X := TopCat.of (ComplexPoint X)) (Y := X.left)
    (fun q x => (q : ENat) <= Order.coheight x) (deeper X)
    (outside X) (outside_bot X) (outside_sup X) (outside_inf X) p b ?_ Z hz
  intro A x q hx depth
  refine Exists.elim (finite_codimension X x) (fun m hm => ?_)
  have le : q <= m := ENat.natCast_le_natCast.mp (depth.trans hm.le)
  have eq : analyticSupport X A = cycleComponentAnalyticClosedSupport X x := by
    apply Closeds.ext
    change Set.preimage (Point.underlying (X := X)) (A : Set X.left) =
      Set.preimage (Point.underlying (X := X)) (closure ({x} : Set X.left))
    rw [hx.def]
  unfold outside
  rw [eq]
  refine And.intro (component_range X x hm q le) ?_
  intro hp
  rcases lt_or_eq_of_le (hp.trans le) with small | same
  next =>
    have sur := (component_range X x hm m le_rfl).1 (2*p) (by omega)
    exact Exists.intro le_top (sur b)
  next => exact Exists.intro le_top (lift x (hm.trans (congrArg Nat.cast same.symm)))

set_option maxRecDepth 3800 in
private theorem supported_period_identity (A : Closeds (ComplexPoint X))
    (c : SupportedClass X A (2*p)) :
    rationalPeriod X p (AlgebraicGeometry.ComplexPoint.forgetSupport Rat X A (2*p) c) =
      (relativeHomologyProjection Rat (supportPair X A) (2*p)).hom.dualMap
        (supportedFunctional X A (2*p) c) :=
  periodEquiv_forget X A (2*p) c

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3600 in
/-- The support in the sheaf model is detected by vanishing against
all homology represented in the open complement. -/
theorem supported_iff_off_periods (Z : Closeds X.left) (v : AmbientClass X (2*p)) :
    (Exists fun c : SupportedClass X (analyticSupport X Z) (2*p) =>
      AlgebraicGeometry.ComplexPoint.forgetSupport Rat X (analyticSupport X Z) (2*p) c = v) <->
      forall b : PeriodDomain X p, representedIn (2*p) (outside X Z) Top.top b ->
        rationalPeriod X p v b = 0 := by
  let A := analyticSupport X Z
  let P := supportPair X A
  let pi := (relativeHomologyProjection Rat P (2*p)).hom
  constructor
  next =>
    intro hv b hb
    refine Exists.elim hv (fun c hc => ?_)
    have zero : pi b = 0 := (relativeProjection_eq_zero_iff P _ b).mpr hb.choose_spec
    rw [<- hc, supported_period_identity]
    exact (congrArg (supportedFunctional X A (2*p) c) zero).trans (map_zero _)
  next =>
    intro h
    have mem : Membership.mem (LinearMap.range pi.dualMap) (rationalPeriod X p v) := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro b hb
      exact h b (Exists.intro le_top ((relativeProjection_eq_zero_iff P _ b).mp hb))
    refine Exists.elim mem (fun f hf => ?_)
    refine Exists.elim ((supportedFunctional X A (2*p)).surjective f) (fun c hc => ?_)
    have inj : Function.Injective (rationalPeriod X p) := (periodEquiv X (2*p)).injective
    exact Exists.intro c (inj ((supported_period_identity X p A c).trans
      ((congrArg pi.dualMap hc).trans hf)))

/-- A support in the correct codimension, with a class in the
upstream rational cohomology group with that support. -/
def hasAlgebraicSupport (v : AmbientClass X (2*p)) : Prop :=
  Exists fun Z : Closeds X.left => codimAtLeast X p Z /\
    Exists fun c : SupportedClass X (analyticSupport X Z) (2*p) =>
      AlgebraicGeometry.ComplexPoint.forgetSupport Rat X (analyticSupport X Z) (2*p) c = v

theorem algebraic_of_closed_support (v : AmbientClass X (2*p))
    (hv : hasAlgebraicSupport X p v) : Membership.mem (algebraicCycleClassSpan X p) v := by
  refine Exists.elim hv (fun Z hz => ?_)
  apply (algebraic_iff_lift_tests X p v).mpr
  exact fun b lift => (supported_iff_off_periods X p Z v).mp hz.2 b
    (avoidsClosed_of_lifts X p b lift Z hz.1)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
private theorem finite_support_cover
    (s : Finset (Subtype fun x : X.left => Order.coheight x = p)) :
    Exists fun Z : Closeds X.left => codimAtLeast X p Z /\
      forall i, Membership.mem s i -> Membership.mem (Z : Set X.left) i.val := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Exists.intro Bot.bot (And.intro ?_ ?_)
    next => intro y hy; exact False.elim hy
    next => simp
  | @insert i s hi ih =>
    refine Exists.elim ih (fun Z hz => ?_)
    let A : Closeds X.left := Closeds.mk (closure ({i.val} : Set X.left)) isClosed_closure
    refine Exists.intro (Max.max A Z) (And.intro ?_ ?_)
    next =>
      intro y hy
      change Membership.mem (closure ({i.val} : Set X.left)) y \/
        Membership.mem (Z : Set X.left) y at hy
      refine Or.elim hy (fun mem => ?_) (hz.1 y)
      have le : y <= i.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr mem)
      exact i.property.ge.trans (Order.coheight_anti le)
    next =>
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | old
      next => exact Or.inl (subset_closure (Set.mem_singleton _))
      next => exact Or.inr (hz.2 j old)

private theorem offComponent_of_outside (Z : Closeds X.left) (b : PeriodDomain X p)
    (out : representedIn (2*p) (outside X Z) Top.top b)
    (x : X.left) (hx : Membership.mem (Z : Set X.left) x) : offComponent X p x b := by
  let Y := TopCat.of (ComplexPoint X)
  let V : Opens Y := Min.min Top.top (cycleComponentAnalyticClosedSupport X x).compl
  have le : outside X Z <= V := by
    intro z hz
    refine And.intro trivial (fun h => hz.2 ?_)
    have sub : closure ({x} : Set X.left) <= (Z : Set X.left) :=
      closure_minimal (Set.singleton_subset_iff.mpr hx) Z.isClosed
    exact sub h
  refine Exists.elim out (fun _ h => Exists.elim h (fun d hd => ?_))
  refine Exists.intro (openHomologyMap (2*p) le d) ?_
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) le
    (show V <= Top.top from le_top)) d).symm.trans hd

set_option maxHeartbeats 1800000 in
/-- The rational cycle span is exactly the set of classes supported
on one algebraic closed subset of the required codimension. -/
theorem algebraic_iff_closed_support (v : AmbientClass X (2*p)) :
    Membership.mem (algebraicCycleClassSpan X p) v <-> hasAlgebraicSupport X p v := by
  refine Iff.intro ?_ (algebraic_of_closed_support X p v)
  intro alg
  refine Exists.elim ((algebraic_iff_finite_period_test X p v).mp alg) (fun s hs => ?_)
  refine Exists.elim (finite_support_cover X p s) (fun Z hz => ?_)
  refine Exists.intro Z (And.intro hz.1 ((supported_iff_off_periods X p Z v).mpr ?_))
  intro b out
  apply hs b
  intro i hi
  exact (componentPeriod_zero_iff X p i.val i.property b).mpr
    (offComponent_of_outside X p Z b out i.val (hz.2 i hi))

/-- The support formulation with the full quantifiers and the
rational Hodge subspace of the pinned statement. -/
theorem hodge_iff_closed_support :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (v : hodgeClasses Rat Y q), hasAlgebraicSupport Y q v.val := by
  constructor
  next =>
    intro h Y _ _ _ q v
    exact (algebraic_iff_closed_support Y q v.val).mp (h Y q v.property)
  next =>
    intro h Y _ _ _ q v hv
    exact (algebraic_iff_closed_support Y q v).mpr (h Y q (Subtype.mk v hv))

end
end LegendreTensor.Hodge
