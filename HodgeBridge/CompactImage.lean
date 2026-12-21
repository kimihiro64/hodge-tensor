/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PowerPeriods

/-!
# Finite images between open sets

Compact induction shrinks both sides of a union. Only the map
between the two intersections in the preceding degree needs to
have finite image.
-/

set_option autoImplicit false

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular
namespace LegendreTensor.Hodge
noncomputable section

local macro "degreeZeroAug" : term =>
  return Lean.mkIdent (Lean.Name.str `TopCat "singularHomology\u2080\u03b5")

/-- On a contractible open the actual rational singular homology
has finite dimension in every degree. -/
theorem contractible_finite_homology (Y : TopCat.{0}) [ContractibleSpace Y] (n : Nat) :
    FiniteDimensional Rat (Homology Rat Y n) := by
  cases n with
  | zero =>
    let f := degreeZeroAug Y (ModuleCat.of Rat Rat)
    exact Module.Finite.of_surjective (inv f).hom (asIso f).symm.toLinearEquiv.surjective
  | succ n =>
    have ex := singularChainComplex_exactAt_of_contractible Rat Y (n+1) (Nat.succ_ne_zero _)
    have z : Limits.IsZero (Homology Rat Y (n+1)) :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ex
    have sub := ModuleCat.isZero_iff_subsingleton.mp z
    infer_instance

variable {Y : TopCat.{0}}

/-- The inclusion between opens on rational homology. -/
def openHomologyMap (n : Nat) {A B : Opens Y} (h : A <= B) :
    LinearMap (RingHom.id Rat)
      (Homology Rat ((Opens.toTopCat Y).obj A) n)
      (Homology Rat ((Opens.toTopCat Y).obj B) n) :=
  homologyMap Rat n ((Opens.toTopCat Y).map (homOfLE h))

/-- Inclusion maps compose using the same ambient topological space. -/
theorem openHomologyMap_comp (n : Nat) {A B C : Opens Y} (h : A <= B) (k : B <= C) :
    openHomologyMap n (h.trans k) = (openHomologyMap n k).comp (openHomologyMap n h) := by
  unfold openHomologyMap homologyMap
  rw [<- homOfLE_comp h k, Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp]

/-- Image finiteness is inherited by every smaller source. -/
theorem openHomologyMap_smaller (n : Nat) {A B C : Opens Y} (h : A <= B) (k : B <= C)
    (finite : FiniteDimensional Rat (LinearMap.range (openHomologyMap n k))) :
    FiniteDimensional Rat (LinearMap.range (openHomologyMap n (h.trans k))) := by
  rw [openHomologyMap_comp n h k]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)

/-- The empty space has zero singular chains in all degrees. -/
theorem empty_finite_homology (Z : TopCat.{0}) [IsEmpty Z] (n : Nat) :
    FiniteDimensional Rat (Homology Rat Z n) := by
  have hz : Limits.IsZero (SingularChainComplex Rat Z) := by
    apply (Limits.IsZero.iff_id_eq_zero _).mpr
    apply HomologicalComplex.hom_ext
    intro i
    apply SSet.chainComplex_hom_ext
    intro s
    exact isEmptyElim ((Z.toSSetObjEquiv _) s Convexity.StdSimplex.barycenter)
  have h : Limits.IsZero (Homology Rat Z n) :=
    (HomologicalComplex.homologyFunctor _ _ n).map_isZero hz
  have sub := ModuleCat.isZero_iff_subsingleton.mp h
  infer_instance

/-- Finite-dimensional image in the homology of the larger open. -/
def openImage (n : Nat) (A B : Opens Y) : Prop :=
  forall i : A <= B, FiniteDimensional Rat (LinearMap.range (openHomologyMap n i))

/-- The precise gluing implication for two nested pairs of opens. -/
def unionImage (Y : TopCat.{0}) (n : Nat) : Prop :=
  forall (A B V W U : Opens Y), A <= V -> B <= W -> V <= U -> W <= U ->
    openImage n V U -> openImage n W U ->
    (forall k : Nat, n = k + 1 -> openImage k (Min.min A B) (Min.min V W)) ->
    openImage n (Max.max A B) U

/-- Shrink both sides of a union before using the lower-degree
comparison. No condition on contractibility of intersections. -/
theorem openImage_shrink [CompactSpace Y] [T2Space Y]
    (basis : forall x : Y, forall U : Opens Y, Membership.mem U x ->
      Exists fun V : Opens Y => Membership.mem V x /\ ContractibleSpace V /\ V <= U)
    (glue : forall n : Nat, unionImage Y n)
    (n : Nat) (A U : Opens Y) (inside : closure (A : Set Y) <= (U : Set Y)) :
    openImage n A U := by
  induction n using Nat.strong_induction_on generalizing A U with
  | h n ih =>
    let P (s : Set Y) := Exists fun V : Opens Y =>
      closure s <= (V : Set Y) /\ V <= U /\ openImage n V U
    have compact : P (closure (A : Set Y)) := by
      refine IsCompact.induction_on (p := P) isClosed_closure.isCompact ?_ ?_ ?_ ?_
      next =>
        refine Exists.intro Bot.bot (And.intro ?_ (And.intro bot_le ?_))
        next =>
          rw [closure_empty]
          exact Set.empty_subset _
        next =>
          intro i
          let Z := (Opens.toTopCat Y).obj Bot.bot
          have emptyZ : IsEmpty Z := IsEmpty.mk (fun x => Opens.mem_bot.mp x.property)
          have dim := empty_finite_homology Z n
          exact LinearMap.finiteDimensional_range _
      next =>
        intro s t h ht
        refine Exists.elim ht (fun V hV => ?_)
        exact Exists.intro V (And.intro ((closure_mono h).trans hV.1) hV.2)
      next =>
        intro s t hs ht
        refine Exists.elim hs (fun V hv => ?_)
        refine Exists.elim ht (fun W hw => ?_)
        refine Exists.elim (normal_exists_closure_subset isClosed_closure V.isOpen hv.1)
          (fun a ha => ?_)
        refine Exists.elim (normal_exists_closure_subset isClosed_closure W.isOpen hw.1)
          (fun b hb => ?_)
        let I := Opens.mk a ha.1
        let J := Opens.mk b hb.1
        have iv : I <= V := Set.Subset.trans subset_closure ha.2.2
        have jw : J <= W := Set.Subset.trans subset_closure hb.2.2
        refine Exists.intro (Max.max I J) (And.intro ?_ (And.intro
          (sup_le (iv.trans hv.2.1) (jw.trans hw.2.1))
          (glue n I J V W U iv jw hv.2.1 hw.2.1 hv.2.2 hw.2.2 ?_)))
        next =>
          rw [closure_union]
          exact Set.union_subset_union ha.2.1 hb.2.1
        next =>
          intro k eq
          apply ih k (by omega)
          intro x hx
          exact Opens.mem_inf.mpr (And.intro
            (ha.2.2 (closure_mono (Set.inter_subset_left (s := a) (t := b)) hx))
            (hb.2.2 (closure_mono (Set.inter_subset_right (s := a) (t := b)) hx)))
      next =>
        intro x hx
        refine Exists.elim (basis x U (inside hx)) (fun V hv => ?_)
        refine Exists.elim (normal_exists_closure_subset (isClosed_singleton (x := x))
          V.isOpen (Set.singleton_subset_iff.mpr hv.1)) (fun a ha => ?_)
        refine Exists.intro a (And.intro
          (mem_nhdsWithin_of_mem_nhds (ha.1.mem_nhds (ha.2.1 (Set.mem_singleton x))))
          (Exists.intro V (And.intro ha.2.2 (And.intro hv.2.2 ?_))))
        intro i
        have contract : ContractibleSpace V := hv.2.1
        have dim : FiniteDimensional Rat (Homology Rat ((Opens.toTopCat Y).obj V) n) :=
          contractible_finite_homology (TopCat.of V) n
        exact LinearMap.finiteDimensional_range _
    refine Exists.elim compact (fun V hv => ?_)
    intro i
    have av : A <= V := Set.Subset.trans subset_closure
      (Set.Subset.trans subset_closure hv.1)
    exact openHomologyMap_smaller n av hv.2.1 (hv.2.2 hv.2.1)

/-- Specialize the compact induction to the exact space supporting
the period tests, including its top-open presentation. -/
theorem period_homology_of_unionImage (X : CycleBase)
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (glue : forall n : Nat, unionImage (TopCat.of (ComplexPoint X)) n) (k : Nat) :
    FiniteDimensional Rat (Homology Rat (supportPair X Top.top).fst k) := by
  let Y := TopCat.of (ComplexPoint X)
  let U : Opens Y := Top.top
  have r := openImage_shrink (Y := Y) (exists_contractibleOpen_le X)
    glue k U U (Set.subset_univ _) le_rfl
  unfold openHomologyMap homologyMap at r
  have uid : homOfLE (le_refl U) = CategoryStruct.id U := Subsingleton.elim _ _
  rw [uid, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    ModuleCat.hom_id, LinearMap.range_id] at r
  let e := Submodule.topEquiv (R := Rat)
    (M := Homology Rat ((Opens.toTopCat Y).obj U) k)
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

/-- For the selected degree the union argument turns the finite
period test into a single simultaneous homology realization. -/
theorem period_answer_of_unionImage (X : CycleBase)
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (glue : forall n : Nat, unionImage (TopCat.of (ComplexPoint X)) n)
    (p : Nat) {V : Type} [AddCommGroup V] [Module Rat V]
    (H C : Submodule Rat V)
    (L : LinearMap (RingHom.id Rat) V
      (Module.Dual Rat (Homology Rat (supportPair X Top.top).fst (2*p))))
    (T : Submodule Rat H) (w : powerPeriods H C L T) :
    Exists fun u : Module.Dual Rat H =>
      Exists fun h : H => u h = 1 /\ visibleClasses H C <= LinearMap.ker u /\
        (T <= LinearMap.ker u \/ (forall x : T.dualAnnihilator, x.val h = 0)) /\
        (forall (U : Type) [AddCommGroup U] [Module Rat U] (n : Nat), powerTest H u h U n) /\
        Exists fun b => answersPeriods H C L u h Set.univ b := by
  refine Exists.elim w (fun u hu => ?_)
  refine Exists.elim hu (fun h hh => ?_)
  have dim := period_homology_of_unionImage X glue (2*p)
  exact Exists.intro u (Exists.intro h (And.intro hh.1 (And.intro hh.2.1
    (And.intro hh.2.2.1 (And.intro hh.2.2.2.1
      (hh.2.2.2.2.2.2.2.1 dim))))))

/-- The period conclusion of a Hodge failure after the two-open step.
The union property is the remaining topological obligation. -/
theorem global_periods_of_unionImage (failure : Not HodgeConjecture)
    (glue : forall (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      forall n : Nat, unionImage (TopCat.of (ComplexPoint X)) n) :
    Exists fun X : CycleBase =>
    Exists fun integral : IsIntegral X.left =>
    Exists fun smooth : Smooth X.hom =>
    Exists fun projective : IsProjective X.hom =>
    Exists fun p : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      let H := hodgeClasses Rat X p
      let C := sSup {Submodule.span Rat {cycleComponentSheafClass X x hx} |
        (x : X.left) (hx : Order.coheight x = p)}
      forall T : Submodule Rat H, Exists fun u : Module.Dual Rat H =>
        Exists fun h : H => u h = 1 /\ visibleClasses H C <= LinearMap.ker u /\
          (T <= LinearMap.ker u \/ (forall x : T.dualAnnihilator, x.val h = 0)) /\
          (forall (U : Type) [AddCommGroup U] [Module Rat U] (n : Nat), powerTest H u h U n) /\
          Exists fun b => answersPeriods H C (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap
            u h Set.univ b := by
  refine Exists.elim (not_hodge_forces_periods failure) (fun X hX => ?_)
  refine Exists.elim hX (fun integral hi => ?_)
  refine Exists.elim hi (fun smooth hs => ?_)
  refine Exists.elim hs (fun projective hp => ?_)
  refine Exists.elim hp (fun p h => ?_)
  refine Exists.intro X (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro p ?_))))
  intro H C T
  exact period_answer_of_unionImage X (glue X) p H C _ T (h T)

end
end LegendreTensor.Hodge
