/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ProbeTransition

/-!
# When the unmodified overlap cannot detect a boundary
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace
open scoped Classical

namespace LegendreTensor.Hodge
noncomputable section

private theorem empty_zero (Y : TopCat.{0}) [IsEmpty Y] :
    Subsingleton (Homology Rat Y 0) := by
  have hz : Limits.IsZero (SingularChainComplex Rat Y) := by
    apply (Limits.IsZero.iff_id_eq_zero _).mpr
    apply HomologicalComplex.hom_ext
    intro i
    apply SSet.chainComplex_hom_ext
    intro a
    exact isEmptyElim ((Y.toSSetObjEquiv _) a Convexity.StdSimplex.barycenter)
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((HomologicalComplex.homologyFunctor _ _ 0).map_isZero hz)

private theorem relative_zero_meets (P : TopPair.{0}) (a : P.fst)
    (h : IsZero (ModuleCat.of Rat (RelativeCohomology Rat P 0))) : Nonempty P.snd := by
  by_contra none
  have : IsEmpty P.snd := not_nonempty_iff.mp none
  have c : Subsingleton (RelativeCohomology Rat P 0) := ModuleCat.isZero_iff_subsingleton.mp h
  let f := (relativeHomologyProjection Rat P 0).hom
  have zero : f (pointH P.fst a) = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff Rat _).mp
    intro l
    refine Exists.elim ((relativeCohomologyEquivDualHomology Rat P 0).surjective l)
      fun v hv => ?_
    rw [<- hv, c.elim v 0, map_zero]
    rfl
  refine Exists.elim ((relativeProjection_eq_zero_iff P 0 _).mp zero) fun u hu => ?_
  rw [(empty_zero P.snd).elim u 0, map_zero] at hu
  exact one_ne_zero ((point_total P.fst a).symm.trans
    ((congrArg (totalH P.fst) hu.symm).trans (map_zero _)))

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p k : Nat) (A : Closeds X.left) (z : X.left) (v : AmbientClass X (2*p))
    (clean : cleanComponent X p k v A z) (pos : 0 < k)

set_option maxHeartbeats 950000 in
include clean pos in
/-- A smooth piece of positive codimension misses part of every
analytic neighborhood inside the current open. -/
theorem away_meets (V : Opens (TopCat.of (ComplexPoint X))) (h : V <= outside X A)
    (y : ComplexPoint X) (hy : Membership.mem V y) :
    Exists fun t => Membership.mem V t /\ Membership.mem (away X A z) t := by
  have push (t : ComplexPoint X) (ht : Membership.mem V t)
      (off : Not (Membership.mem (cycleComponentSupport X z) t)) :
      Membership.mem (away X A z) t :=
    And.intro trivial (fun hit => Or.elim hit (h ht).2 off)
  by_cases yz : Membership.mem (cycleComponentSupport X z) y
  next =>
    have smooth : Membership.mem (cycleComponentSmoothSupportAmbientOpen X z) y :=
      fun bad => (h hy).2 (clean.2.2.2.1 bad)
    refine Exists.elim (cycleComponentSmoothSupport_exists_relativeCohomology_vanishing
      X z clean.2.1 y yz smooth V hy) fun W hw => ?_
    let P := neighborhoodSupportComplementPair (W : Set (ComplexPoint X))
      (cycleComponentSupport X z)
    have hit := relative_zero_meets P (Subtype.mk y hw.2.1) (hw.2.2 0 (by omega))
    let w : Subtype (fun t : (W : Set (ComplexPoint X)) =>
      Not (Membership.mem (cycleComponentSupport X z) t.val)) := hit.some
    have mem := hw.1 w.val.property
    exact Exists.intro w.val.val (And.intro mem (push _ mem w.property))
  next => exact Exists.intro y (And.intro hy (push _ hy yz))

include clean pos in
theorem overlap_adherent (U V : Opens (TopCat.of (ComplexPoint X)))
    (old : away X A z <= U) (sub : V <= outside X A)
    (q : ContinuousMap V (ProbeSpace p)) (y : V) :
    Membership.mem (closure (Set.range (overlapTuple X p V q U))) (q y) := by
  apply mem_closure_iff.mpr
  intro D d hit
  let B := Set.preimage q D
  let S := Set.image (fun t : V => t.val) B
  have op : IsOpen S :=
    V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (d.preimage q.continuous)
  let W : Opens (TopCat.of (ComplexPoint X)) := Opens.mk S op
  have le : W <= V := by
    intro t ht
    refine Exists.elim ht fun a ha => ?_
    rw [<- ha.2]
    exact a.property
  have mem : Membership.mem W y.val := Exists.intro y (And.intro hit rfl)
  refine Exists.elim (away_meets X p k A z v clean pos W (le.trans sub) y.val mem)
    fun t ht => Exists.elim ht.1 fun a ha => ?_
  have eq : a.val = t := ha.2
  let b : (Min.min V U : Opens (TopCat.of (ComplexPoint X))) :=
    Subtype.mk a.val (And.intro a.property (old (by rw [eq]; exact ht.2)))
  exact Exists.intro (q a) (And.intro ha.1 (Exists.intro b rfl))

local macro "exactLinkStart" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2081")

set_option maxHeartbeats 1100000 in
include clean pos in
/-- Every separated exterior measurement on the unshrunk overlap
extends over V and kills every matched boundary. -/
theorem raw_exterior_zero (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))
    (old : away X A z <= U) (sub : V <= outside X A)
    (q : ContinuousMap V (ProbeSpace p)) (K : Set (ProbeSpace p))
    (gap : forall a, Membership.mem K a ->
      Not (Membership.mem (closure (Set.range (overlapTuple X p V q U))) a))
    (b : OpenGroup (2*p-1) (Min.min V U)) (d : OpenGroup (2*p) (Max.max V U))
    (matchB : matched p hp U V b d) : exteriorReading X p V q U K gap b = 0 := by
  have safe (y : V) : Not (Membership.mem K (q y)) :=
    fun h => gap _ h (overlap_adherent X p k A z v clean pos U V old sub q y)
  let Y := TopCat.of (ComplexPoint X)
  let j := (Opens.toTopCat Y).map (homOfLE (show Min.min V U <= V from inf_le_left))
  let r := exteriorMap (T := (Opens.toTopCat Y).obj V) q K safe
  have kill : homologyMap Rat (2*p-1) j b = 0 := by
    refine Exists.elim matchB fun w hw => ?_
    rw [<- hw.1]
    let P := cutPair V U
    have ex := exactLinkStart (relativeChainShortComplex_shortExact Rat P) (2*p) (2*p-1)
      (by change 2*p-1+1 = 2*p; omega)
    have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex
    exact (he _).mpr (Exists.intro w rfl)
  exact (DFunLike.congr_fun (homologyMap_comp Rat (2*p-1) j r) b).trans
    ((congrArg (homologyMap Rat (2*p-1) r) kill).trans (map_zero _))

/-- The condition is relative to the original union. Closing the
preimage in V alone would lose possible accumulation on its boundary. -/
def confined (U V : Opens (TopCat.of (ComplexPoint X)))
    (q : ContinuousMap V (ProbeSpace p)) (K : Set (ProbeSpace p)) : Prop :=
  Exists fun D : Set (ProbeSpace p) => IsOpen D /\ K <= D /\
    forall t, Membership.mem (Max.max V U) t ->
      Membership.mem (closure (Set.image (fun y : V => y.val) (Set.preimage q D))) t ->
      Membership.mem V t

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem shrink_iff (U V : Opens (TopCat.of (ComplexPoint X)))
    (q : ContinuousMap V (ProbeSpace p)) (K : Set (ProbeSpace p)) :
    confined X p U V q K <->
      Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
        W <= U /\ Max.max V W = Max.max V U /\
        forall a, Membership.mem K a ->
          Not (Membership.mem (closure (Set.range (overlapTuple X p V q W))) a) := by
  constructor
  next =>
    intro good
    refine Exists.elim good fun D hd => ?_
    let C := closure (Set.image (fun y : V => y.val) (Set.preimage q D))
    let N : Opens (TopCat.of (ComplexPoint X)) := Opens.mk (Set.compl C)
      isClosed_closure.isOpen_compl
    let W := Min.min U N
    refine Exists.intro W (And.intro inf_le_left (And.intro ?_ ?_))
    next =>
      apply le_antisymm (sup_le_sup le_rfl inf_le_left)
      intro t ht
      by_cases hv : Membership.mem V t
      next => exact Or.inl hv
      next => exact Or.inr (And.intro (Or.resolve_left ht hv)
        (fun hit => hv (hd.2.2 t ht hit)))
    next =>
      intro a ha cl
      refine Exists.elim (mem_closure_iff.mp cl D hd.1 (hd.2.1 ha)) fun b hb =>
        Exists.elim hb.2 fun y hy => ?_
      apply y.property.2.2
      have hit : Membership.mem D (overlapTuple X p V q W y) := by
        rw [hy]
        exact hb.1
      exact subset_closure (Exists.intro (Subtype.mk y.val y.property.1) (And.intro hit rfl))
  next =>
    intro good
    refine Exists.elim good fun W hw => ?_
    let D := Set.compl (closure (Set.range (overlapTuple X p V q W)))
    refine Exists.intro D (And.intro isClosed_closure.isOpen_compl
      (And.intro (fun a ha => hw.2.2 a ha) ?_))
    intro t ht cl
    rw [<- hw.2.1] at ht
    refine Or.elim ht (fun h => h) fun mem => False.elim ?_
    refine Exists.elim (mem_closure_iff.mp cl _ W.isOpen mem) fun b hb =>
      Exists.elim hb.2 fun y hy => ?_
    have eq : y.val = b := hy.2
    have wy : Membership.mem W y.val := by rw [eq]; exact hb.1
    let w : (Min.min V W : Opens (TopCat.of (ComplexPoint X))) :=
      Subtype.mk y.val (And.intro y.property wy)
    exact hy.1 (subset_closure (Exists.intro w rfl))

variable (c : RelativeCohomology Rat (stratumPair X A z) (2*p))

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2000000 in
include clean pos in
/-- Every last choice of the minimum witness exhibits the collision.
A confined obstacle permits replacement of the earlier patch without
losing the original lift or its unit measurement. -/
theorem finite_witness_collision (hp : 0 < p) (x : PeriodDomain X p)
    (witness : finiteWitness X p A z c hp v x) :
    Exists fun u : PatchCycles X p A => patchPush X p A u = x /\
    Exists fun s : Finset (Label X p A z c) => 2 <= s.card /\
    forall i, Membership.mem s i ->
      let W := addPatches (away X A z) (piece X p A z c) (s.erase i)
      let T := piece X p A z c i
      let hw := patches_le (away_le X A z) (piece_le X p A z c) (s.erase i)
      let ht := piece_le X p A z c i
      let j := openHomologyMap (2*p) (sup_le ht hw)
      (Exists fun b => Exists fun d => matched p hp W T b d /\
        j d = u /\ onOpen X p A v (j d) = 1 /\
        forall (q : ContinuousMap T (ProbeSpace p)) (K : Set (ProbeSpace p))
          (gap : forall a, Membership.mem K a ->
            Not (Membership.mem (closure (Set.range (overlapTuple X p T q W))) a)),
          exteriorReading X p T q W K gap b = 0) /\
      forall (q : ContinuousMap T (ProbeSpace p)) (K : Set (ProbeSpace p)),
        confined X p W T q K ->
        Exists fun R : Opens (TopCat.of (ComplexPoint X)) => Exists fun sub : R <= W =>
          Max.max T R = Max.max T W /\
          (forall a, Membership.mem K a ->
            Not (Membership.mem (closure (Set.range (overlapTuple X p T q R))) a)) /\
          let J := openHomologyMap (2*p) (sup_le ht (sub.trans hw))
          Exists fun L => overlapReading p hp R T ((onOpen X p A v).comp J) L /\
            Exists fun b => Exists fun d => matched p hp R T b d /\ L b = 1 /\ J d = u := by
  refine Exists.elim witness.2 fun u hu => Exists.elim hu.2 fun s hs =>
    Exists.intro u (And.intro hu.1 (Exists.intro s (And.intro hs.1 ?_)))
  intro i hi W T hw ht j
  have one : onOpen X p A v u = 1 :=
    (congrArg (rationalPeriod X p v) hu.1).trans witness.1
  refine Exists.elim (hs.2.2 i hi) fun L hL => Exists.elim hL.2.2 fun b hb =>
    Exists.elim hb fun d hd => ?_
  have eq : j d = u := hd.2.2.2
  constructor
  next =>
    refine Exists.intro b (Exists.intro d (And.intro hd.1 (And.intro eq
      (And.intro ((congrArg (onOpen X p A v) eq).trans one) ?_))))
    intro q K gap
    exact raw_exterior_zero X p k A z v clean pos hp W T le_sup_left ht q K gap b d hd.1
  next =>
    intro q K confinedK
    refine Exists.elim ((shrink_iff X p W T q K).mp confinedK) fun R hr =>
      Exists.intro R (Exists.intro hr.1 (And.intro hr.2.1 (And.intro hr.2.2 ?_)))
    let inc := hr.1.trans hw
    let J := openHomologyMap (2*p) (sup_le ht inc)
    have lift : Exists fun a => J a = u :=
      Exists.intro (openHomologyMap (2*p) hr.2.1.ge d)
        ((DFunLike.congr_fun (openHomologyMap_comp (2*p) hr.2.1.ge
          (sup_le ht inc)) d).symm.trans eq)
    have prev (y) : onOpen X p A v (openHomologyMap (2*p) inc y) = 0 := by
      have old := hs.2.1 _ (Finset.card_erase_lt_of_mem hi) (openHomologyMap (2*p) hr.1 y)
      exact (congrArg (onOpen X p A v)
        (DFunLike.congr_fun (openHomologyMap_comp (2*p) hr.1 hw) y)).trans old
    have ct : ContractibleSpace T := i.property.1
    refine Exists.elim (overlap_unit hp (onOpen X p A v) inc ht prev u one lift) fun F hF =>
      Exists.elim hF.2.2 fun e he => Exists.elim he fun w hew =>
        Exists.intro F (And.intro hF.1 (Exists.intro e (Exists.intro w
          (And.intro hew.1 hew.2.2))))

end
end LegendreTensor.Hodge
