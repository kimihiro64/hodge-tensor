/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 LegendreTensor contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FiniteRecovery
import SupportNaturality

/-!
# Recovering rational cycles by testing their periods

The empty-subspace argument generalizes the degree-zero computation
of the Formal Conjectures Authors in FundamentalClassGenerator at
HodgeConjecture revision 2ead713179628a3c738197d5996f51c8a9c886ac.

All test functionals below are evaluations of normalized supported
classes on the relative images of rational homology. The theorems
give criteria. Existence of the required selections for Hodge classes
is open.
-/

set_option autoImplicit false
open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory.Limits AlgebraicTopology.Singular TopCat.Sheaf
open CategoryTheory.Abelian
namespace LegendreTensor.Hodge
noncomputable section

-- ASCII spelling of the categorical zero-map lemma for cokernels.
local macro "projectionIsoOfZero" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.cokernel "\u03c0_of_zero")

/-- Empty subspaces have no singular simplices, so absolute and
relative chains agree. -/
theorem emptyPairProjection_isIso (P : TopPair.{0}) (hempty : IsEmpty P.snd) :
    IsIso (relativeChainProjection Rat P) := by
  have hz : ((chainPairFunctor Rat).obj P).hom = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    apply SSet.chainComplex_hom_ext
    intro s
    exact (hempty.false ((P.snd.toSSetObjEquiv _) s Convexity.StdSimplex.barycenter)).elim
  exact projectionIsoOfZero hz

/-- The excluded part of the full support pair is empty. -/
theorem fullPair_empty (X : CycleBase) : IsEmpty (supportPair X Top.top).snd := by
  constructor
  intro y
  exact y.property.2 (Set.mem_univ _)

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

set_option maxHeartbeats 1500000 in
/-- Integration on rational homology of the top open separates
ambient classes and realizes every rational functional. -/
def periodEquiv (n : Nat) : AddEquiv (AmbientClass X n)
    (Module.Dual Rat (Homology Rat (supportPair X Top.top).fst n)) := by
  let P := supportPair X Top.top
  haveI : IsIso (relativeChainProjection Rat P) := emptyPairProjection_isIso P (fullPair_empty X)
  let e := (HomologicalComplex.homologyMapIso (asIso (relativeChainProjection Rat P)) n)
  exact ((fullSupportEquiv X n).symm.trans (supportedFunctional X Top.top n)).trans
    e.toLinearEquiv.dualMap.toAddEquiv

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- Evaluation uses the projection to relative homology at full support. -/
theorem periodEquiv_apply (n : Nat) (a : AmbientClass X n)
    (c : Homology Rat (supportPair X Top.top).fst n) :
    periodEquiv X n a c =
      supportedEvaluation X Top.top n ((fullSupportEquiv X n).symm a) c := by
  dsimp only [periodEquiv, AddEquiv.trans_apply, supportedEvaluation]
  rfl

set_option maxHeartbeats 1300000 in
/-- The absolute period of a forgotten class equals evaluation on the
relative image of the same homology class. -/
theorem periodEquiv_forget (Z : Closeds (ComplexPoint X)) (n : Nat) (a : SupportedClass X Z n) :
    periodEquiv X n (AlgebraicGeometry.ComplexPoint.forgetSupport Rat X Z n a) =
    supportedEvaluation X Z n a := by
  let Y := TopCat.of (ComplexPoint X)
  have h : (Top.top : Closeds Y).compl <= Z.compl := by
    have he : (Top.top : Closeds Y).compl = Bot.bot := by ext; simp
    rw [he]
    exact bot_le
  let f := enlargePair X (A := Z) (B := Top.top) h
  have hf : TopPair.Hom.fst f = CategoryStruct.id (supportPair X Z).fst := by
    change (Opens.toTopCat Y).map (CategoryStruct.id Top.top) = _
    exact (Opens.toTopCat Y).map_id _
  have he := supportedSingularEquiv_enlarge X (A := Z) (B := Top.top) h n a
  apply LinearMap.ext
  intro c
  rw [periodEquiv_apply, fullSupport_lift X Z n a h]
  have hz := relativeProjection_natural f n c
  erw [hf, homologyMap_id] at hz
  let d := (relativeHomologyProjection Rat (supportPair X Top.top) n).hom c
  refine (congrArg (fun u => relativeCohomologyEquivDualHomology Rat
    (supportPair X Top.top) n u d) he).trans ?_
  refine (relativeCohomologyEquivDualHomology_relativeCohomologyMap Rat n f
    (supportedSingularEquiv X Z n a) d).trans ?_
  exact congrArg (supportedFunctional X Z n a) hz

/-- The signal of each actual component is computed by its normalized
supported class, evaluated after the relative projection. -/
def componentPeriod (p : Nat) (x : X.left) (hx : Order.coheight x = p) :
    Module.Dual Rat (Homology Rat (supportPair X Top.top).fst (2*p)) :=
  supportedEvaluation X (cycleComponentAnalyticClosedSupport X x) (2*p)
    (cycleComponentSupportedInjectiveClass X x hx)

/-- Periods contributed by one finite selection of actual components. -/
def selectedPeriods (p : Nat)
    (s : Finset (Subtype fun x : X.left => Order.coheight x = p)) :
    Submodule Rat (Module.Dual Rat (Homology Rat (supportPair X Top.top).fst (2*p))) :=
  Submodule.span Rat (Set.image (fun i : Subtype fun x : X.left => Order.coheight x = p =>
    componentPeriod X p i.val i.property) (s : Set _))

set_option maxHeartbeats 1400000 in
/-- Exact test of a period residual against selected components. It
uses just the finite span of the selected functionals, so the ambient
homology space need not be finite dimensional. -/
theorem mem_selectedPeriods_iff (p : Nat)
    (s : Finset (Subtype fun x : X.left => Order.coheight x = p))
    (r : Module.Dual Rat (Homology Rat (supportPair X Top.top).fst (2*p))) :
    Membership.mem (selectedPeriods X p s) r <->
      forall c, (forall i, Membership.mem s i -> componentPeriod X p i.val i.property c = 0) ->
        r c = 0 := by
  let V := Homology Rat (supportPair X Top.top).fst (2*p)
  let S := selectedPeriods X p s
  have hfin : FiniteDimensional Rat S := by
    unfold S selectedPeriods
    exact FiniteDimensional.span_of_finite Rat ((Finset.finite_toSet s).image _)
  have hdouble : S.dualCoannihilator.dualAnnihilator = S :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  change Membership.mem S r <-> _
  rw [<- hdouble, Submodule.mem_dualAnnihilator]
  apply forall_congr'
  intro c
  have hc : Membership.mem S.dualCoannihilator c <->
      forall i, Membership.mem s i -> componentPeriod X p i.val i.property c = 0 := by
    rw [Submodule.mem_dualCoannihilator]
    change S <= LinearMap.ker (Module.Dual.eval Rat V c) <-> _
    unfold S selectedPeriods
    rw [Submodule.span_le]
    constructor
    next =>
      intro h i hi
      exact h (Set.mem_image_of_mem _ hi)
    next =>
      intro h y hy
      refine Exists.elim hy (fun i hi => ?_)
      rw [<- hi.2]
      exact h i hi.1
  exact imp_congr hc Iff.rfl

set_option maxHeartbeats 1200000 in
/-- Membership in the span of all component periods is detected using
one fixed finite selection for every test class. -/
theorem periodSpan_iff_finite_test (p : Nat)
    (r : Module.Dual Rat (Homology Rat (supportPair X Top.top).fst (2*p))) :
    Membership.mem (sSup {Submodule.span Rat {componentPeriod X p x hx} |
      (x : X.left) (hx : Order.coheight x = p)}) r <->
      Exists fun s : Finset (Subtype fun x : X.left => Order.coheight x = p) =>
        forall c, (forall i, Membership.mem s i -> componentPeriod X p i.val i.property c = 0) ->
          r c = 0 := by
  classical
  have expand {T M : Type} [AddCommGroup M] [Module Rat M]
      (P : T -> Prop) (v : forall x : T, P x -> M) :
      sSup {Submodule.span Rat {v x hx} | (x : T) (hx : P x)} =
        iSup (fun s : Finset (Subtype P) =>
          Submodule.span Rat (Set.image (fun i : Subtype P => v i.val i.property)
            (s : Set (Subtype P)))) := by
    classical
    let J := Subtype P
    let g := fun i : J => v i.val i.property
    let L := fun s : Finset J => Submodule.span Rat (Set.image g (s : Set J))
    change _ = iSup L
    apply le_antisymm
    next =>
      apply sSup_le
      intro M hM
      refine Exists.elim hM (fun x hx => ?_)
      refine Exists.elim hx (fun hp hm => ?_)
      subst M
      rw [Submodule.span_singleton_le_iff_mem]
      let i : J := Subtype.mk x hp
      refine (le_iSup L ({i} : Finset J)) ?_
      apply Submodule.subset_span
      exact Exists.intro i (And.intro (Finset.mem_singleton_self _) rfl)
    next =>
      apply iSup_le
      intro s
      apply Submodule.span_le.mpr
      intro b hb
      refine Exists.elim hb (fun i hi => ?_)
      rw [<- hi.2]
      refine (le_sSup (a := Submodule.span Rat {g i}) ?_) ?_
      next => exact Exists.intro i.val (Exists.intro i.property rfl)
      next => exact Submodule.subset_span (Set.mem_singleton _)
  let J := Subtype fun x : X.left => Order.coheight x = p
  have eq : sSup {Submodule.span Rat {componentPeriod X p x hx} |
      (x : X.left) (hx : Order.coheight x = p)} = iSup (selectedPeriods X p) :=
    expand (fun x : X.left => Order.coheight x = p) (componentPeriod X p)
  have hm : Monotone (selectedPeriods X p) := by
    intro s t h
    exact Submodule.span_mono (Set.image_mono (show (s : Set J) <= (t : Set J) from h))
  rw [eq, Submodule.mem_iSup_of_directed _ hm.directed_le]
  exact exists_congr fun s => mem_selectedPeriods_iff X p s r

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2048 in
/-- The full algebraic cycle space, embedded by taking periods, is
generated by the relative period functionals of the components. -/
theorem periodMap_cycleSpan (p : Nat) :
    (algebraicCycleClassSpan X p).map
      (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap =
    sSup {Submodule.span Rat {componentPeriod X p x hx} |
      (x : X.left) (hx : Order.coheight x = p)} := by
  let L := (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap
  have he (x : X.left) (hx : Order.coheight x = p) :
      L (cycleComponentSheafClass X x hx) = componentPeriod X p x hx :=
    by
      change periodEquiv X (2*p) (cycleComponentSheafClass X x hx) = _
      unfold cycleComponentSheafClass componentPeriod
      exact periodEquiv_forget X (cycleComponentAnalyticClosedSupport X x) (2*p)
        (cycleComponentSupportedInjectiveClass X x hx)
  have transport {T A B : Type} [AddCommGroup A] [Module Rat A] [AddCommGroup B]
      [Module Rat B] (P : T -> Prop) (v : forall x : T, P x -> A)
      (w : forall x : T, P x -> B) (f : LinearMap (RingHom.id Rat) A B)
      (he : forall x hx, f (v x hx) = w x hx) :
      (sSup {Submodule.span Rat {v x hx} | (x : T) (hx : P x)}).map f =
        sSup {Submodule.span Rat {w x hx} | (x : T) (hx : P x)} := by
    apply le_antisymm
    next =>
      apply Submodule.map_le_iff_le_comap.mpr
      apply sSup_le
      intro M hM
      refine Exists.elim hM (fun x hx => ?_)
      refine Exists.elim hx (fun hp hm => ?_)
      subst M
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, he x hp]
      refine (le_sSup (a := Submodule.span Rat {w x hp}) ?_) ?_
      next => exact Exists.intro x (Exists.intro hp rfl)
      next => exact Submodule.subset_span (Set.mem_singleton _)
    next =>
      apply sSup_le
      intro M hM
      refine Exists.elim hM (fun x hx => ?_)
      refine Exists.elim hx (fun hp hm => ?_)
      subst M
      rw [Submodule.span_singleton_le_iff_mem]
      refine Submodule.mem_map.mpr (Exists.intro (v x hp)
        (And.intro ?_ (he x hp)))
      refine (le_sSup (a := Submodule.span Rat {v x hp}) ?_) ?_
      next => exact Exists.intro x (Exists.intro hp rfl)
      next => exact Submodule.subset_span (Set.mem_singleton _)
  exact transport (fun x : X.left => Order.coheight x = p)
    (fun x hx => cycleComponentSheafClass X x hx) (componentPeriod X p) L he

set_option maxHeartbeats 1500000 in
/-- Finite detection of the target period suffices. The finite set is
chosen before the test homology class, while the component detected
by a particular test can vary. No basis for ambient homology is assumed. -/
theorem algebraic_iff_finite_period_test (p : Nat) (a : AmbientClass X (2*p)) :
    Membership.mem (algebraicCycleClassSpan X p) a <->
      Exists fun s : Finset (Subtype fun x : X.left => Order.coheight x = p) =>
        forall c, (forall i, Membership.mem s i -> componentPeriod X p i.val i.property c = 0) ->
          periodEquiv X (2*p) a c = 0 := by
  let L := (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap
  have hi : Function.Injective L := (periodEquiv X (2*p)).injective
  have e := Submodule.comap_map_eq_of_injective hi (algebraicCycleClassSpan X p)
  rw [<- e, Submodule.mem_comap]
  unfold L
  rw [periodMap_cycleSpan X p]
  exact periodSpan_iff_finite_test X p (periodEquiv X (2*p) a)

set_option maxHeartbeats 1600000 in
/-- Under failure of period recovery, one integer signature works for
all finite selections. Only the rational homology class realizing the
signature is allowed to depend on the selected components. -/
theorem uniform_period_observers (p : Nat)
    (r : Module.Dual Rat (Homology Rat (supportPair X Top.top).fst (2*p)))
    (hr : Not (Membership.mem (sSup {Submodule.span Rat {componentPeriod X p x hx} |
      (x : X.left) (hx : Order.coheight x = p)}) r))
    {m : Nat} (g : Fin m -> Module.Dual Rat (Homology Rat (supportPair X Top.top).fst (2*p))) :
    Exists fun D : Nat => Exists fun b : Fin m -> Int => And (0 < D)
      (forall s : Finset (Subtype fun x : X.left => Order.coheight x = p),
        Exists fun c : Homology Rat (supportPair X Top.top).fst (2*p) =>
          And (r c = (D : Rat)) (And (forall j, g j c = (b j : Rat))
            (forall i, Membership.mem s i -> componentPeriod X p i.val i.property c = 0))) := by
  classical
  let J := Subtype fun x : X.left => Order.coheight x = p
  let v := fun i : J => componentPeriod X p i.val i.property
  let H := Homology Rat (supportPair X Top.top).fst (2*p)
  refine Exists.elim (Submodule.exists_integral_observer hr g) (fun f hf => ?_)
  refine Exists.elim hf (fun D hD => ?_)
  refine Exists.elim hD (fun b hb => ?_)
  refine Exists.intro D (Exists.intro b (And.intro hb.2.1 ?_))
  intro s
  let T := Set.image v (s : Set J)
  let A := insert r (Set.range g : Set (Module.Dual Rat H))
  let W := Max.max (Submodule.span Rat A) (Submodule.span Rat T)
  have finiteA := (Set.finite_range g).insert r
  have finiteT := (Finset.finite_toSet s).image v
  have hfin : FiniteDimensional Rat W := by
    unfold W
    rw [<- Submodule.span_union]
    exact FiniteDimensional.span_of_finite Rat (finiteA.union finiteT)
  have q := (Subspace.quotDualCoannihilatorToDual_bijective W).surjective
    (f.comp W.subtype)
  refine Exists.elim q (fun y hy => ?_)
  refine Exists.elim (Submodule.Quotient.mk_surjective _ y) (fun c hc => ?_)
  rw [<- hc] at hy
  have eval (x : Module.Dual Rat H) (hx : Membership.mem W x) : x c = f x :=
    DFunLike.congr_fun hy (Subtype.mk x hx)
  have left : Submodule.span Rat A <= W := by
    unfold W
    exact le_sup_left
  have right : Submodule.span Rat T <= W := by
    unfold W
    exact le_sup_right
  refine Exists.intro c (And.intro ?_ (And.intro ?_ ?_))
  next => exact (eval r (left (Submodule.subset_span (Set.mem_insert _ _)))).trans hb.2.2.1
  next =>
    intro j
    exact (eval (g j) (left (Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_range_self j))))).trans (hb.2.2.2 j)
  next =>
    intro i hi
    refine (eval (v i) (right (Submodule.subset_span (Set.mem_image_of_mem v hi)))).trans ?_
    apply LinearMap.mem_ker.mp
    apply hb.1
    refine (le_sSup (a := Submodule.span Rat {v i}) ?_) ?_
    next => exact Exists.intro i.val (Exists.intro i.property rfl)
    next => exact Submodule.subset_span (Set.mem_singleton _)

set_option maxHeartbeats 1000000 in
/-- A necessary cost for a test imposed by a homology observer. A
strict label saving forces at least one of the two thresholds. -/
theorem saving_requires_period_cost (p : Nat)
    (r : Module.Dual Rat (Homology Rat (supportPair X Top.top).fst (2*p)))
    {m : Nat} (g : Fin m -> Module.Dual Rat (Homology Rat (supportPair X Top.top).fst (2*p)))
    (s : Finset (Subtype fun x : X.left => Order.coheight x = p))
    (c : Homology Rat (supportPair X Top.top).fst (2*p))
    (hs : forall i, Membership.mem s i -> componentPeriod X p i.val i.property c = 0)
    {D : Nat} (hD : 0 < D) (hr : r c = (D : Rat))
    (b : Fin m -> Int) (hg : forall i, g i c = (b i : Rat))
    (B d t : Nat) (h : (selectedPeriods X p s).HasLabelSaving r g B d t) :
    Or ((B : Int) <= Finset.univ.sum (fun i => |b i|)) (2 ^ d <= D) := by
  let V := Homology Rat (supportPair X Top.top).fst (2*p)
  let ev := Module.Dual.eval Rat V c
  have ann : selectedPeriods X p s <= LinearMap.ker ev := by
    intro x hx
    exact (mem_selectedPeriods_iff X p s x).mp hx c hs
  by_cases cost : Finset.univ.sum (fun i => |b i|) < (B : Int)
  next =>
    apply Or.inr
    apply le_of_not_gt
    intro gap
    refine Exists.elim h.collision (fun i hi => ?_)
    refine Exists.elim hi (fun j hj => ?_)
    exact hj.1 (Submodule.LabelMatch.eq ann hD hr hg cost gap hj.2)
  next => exact Or.inl (le_of_not_gt cost)

set_option maxHeartbeats 1500000 in
/-- The actual Hodge assertion for X and p is equivalent to finite
comparisons using normalized relative period measurements. -/
theorem algebraicity_iff_period_comparisons (p : Nat) :
    hodgeClasses Rat X p <= algebraicCycleClassSpan X p <->
      finiteComparisons
        ((hodgeClasses Rat X p).map (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap)
        (fun x : X.left => Order.coheight x = p) (componentPeriod X p) := by
  rw [<- finiteComparisons_iff, <- periodMap_cycleSpan X p]
  have hi : Function.Injective (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap :=
    (periodEquiv X (2*p)).injective
  exact (Submodule.map_le_map_iff_of_injective hi _ _).symm

set_option maxHeartbeats 1400000 in
/-- No finite Betti assumption. Constructing these comparisons remains open. -/
theorem hodge_iff_period_comparisons :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (q : Nat),
        finiteComparisons
          ((hodgeClasses Rat Y q).map (periodEquiv Y (2*q)).toAddMonoidHom.toRatLinearMap)
          (fun y : Y.left => Order.coheight y = q) (componentPeriod Y q) := by
  unfold HodgeConjecture
  constructor
  next =>
    intro h Y _ _ _ q
    exact (algebraicity_iff_period_comparisons Y q).mp (h Y q)
  next =>
    intro h Y _ _ _ q
    exact (algebraicity_iff_period_comparisons Y q).mpr (h Y q)

end
end LegendreTensor.Hodge
