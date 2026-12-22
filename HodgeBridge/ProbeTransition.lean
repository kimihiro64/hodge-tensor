/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CoordinateProbe
import MeasuredSupport

/-!
# Testing one analytic transition by several regular tuples at once
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (pos : 0 < p)
    (U V : Opens (TopCat.of (ComplexPoint X)))

/-- The overlap cycle vanishes on every measurement extending over B. -/
private def nullOn (B : Opens (TopCat.of (ComplexPoint X))) (bv : B <= V)
    (z : OpenGroup (2*p-1) (Min.min V U)) : Prop :=
  let Y := TopCat.of (ComplexPoint X)
  forall (R : TopCat.{0}) (f : Quiver.Hom ((Opens.toTopCat Y).obj (Min.min V U)) R)
    (g : Quiver.Hom ((Opens.toTopCat Y).obj B) R),
    CategoryStruct.comp ((Opens.toTopCat Y).map
      (homOfLE (show Min.min B U <= Min.min V U from inf_le_inf bv le_rfl))) f =
      CategoryStruct.comp ((Opens.toTopCat Y).map
        (homOfLE (show Min.min B U <= B from inf_le_left))) g ->
    homologyMap Rat (2*p-1) f z = 0

set_option maxHeartbeats 1200000 in
include pos in
private theorem choose_levels (q : ContinuousMap V (ProbeSpace p))
    (regular : fromSections X V p q) (K : Set (ProbeSpace p)) (compact : IsCompact K)
    (gap : forall a, Membership.mem K a ->
      Not (Membership.mem (closure (Set.range (overlapTuple X p V q U))) a)) :
    Exists fun s : Finset (ProbeSpace p) =>
      codimAtLeast X p (levelFamily X p V q s) /\
      forall B : Opens (TopCat.of (ComplexPoint X)), forall bv : B <= V,
      B <= outside X (levelFamily X p V q s) ->
      forall z, nullOn X p U V B bv z -> exteriorReading X p V q U K gap z = 0 := by
  classical
  let t := overlapTuple X p V q U
  refine Exists.elim (exterior_tests t pos K compact gap _
    (dense_levels X p V q (sectionTuple_levels X V p q regular))) fun s hs =>
    Exists.elim hs fun safe tests => Exists.intro s (And.intro ?_ ?_)
  next =>
    have good := tests.1
    unfold levelFamily
    clear tests safe hs
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact fun _ h => False.elim h
    | @insert b s _ ih =>
      rw [Finset.sup_insert]
      have db := good b (Finset.mem_insert_self _ _)
      have ds := ih (fun a ha => good a (Finset.mem_insert_of_mem ha))
      exact fun z hz => Or.elim hz (db z) (ds z)
  next =>
    intro B bv away z silent
    apply tests.2 z
    intro a ha
    let j : B -> V := fun y => Subtype.mk y.val (bv y.property)
    have c : Continuous j := continuous_subtype_val.subtype_mk _
    have off (y : B) : Not (q (j y) = a) := by
      intro eq
      apply (away y.property).2
      have sub : levelClosure X p V q a <= levelFamily X p V q s := Finset.le_sup ha
      apply sub
      exact subset_closure (Exists.intro (j y) (And.intro eq rfl))
    let map : Quiver.Hom ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj B)
        (TopCat.of (Set.compl ({a} : Set (ProbeSpace p)))) :=
      TopCat.ofHom (ContinuousMap.mk (fun y => Subtype.mk (q (j y)) (off y))
        ((q.continuous.comp c).subtype_mk off))
    exact silent _ (exteriorMap t {a} (safe a ha)) map (TopCat.ext (fun _ => rfl))

variable {I : Type} [Fintype I]
    (q : I -> ContinuousMap V (ProbeSpace p)) (K : I -> Set (ProbeSpace p))
    (regular : forall i, fromSections X V p (q i))
    (compact : forall i, IsCompact (K i))
    (gap : forall i a, Membership.mem (K i) a ->
      Not (Membership.mem (closure (Set.range (overlapTuple X p V (q i) U))) a))

def probeSupport (s : I -> Finset (ProbeSpace p)) : Closeds X.left :=
  Finset.univ.sup (fun i => levelFamily X p V (q i) (s i))

set_option maxHeartbeats 1700000 in
include regular compact in
/-- The tuple family and its supports are fixed before the lift.
One boundary represents the lift and vanishes in all target exteriors. -/
theorem joint_measure :
    Exists fun s : I -> Finset (ProbeSpace p) =>
      codimAtLeast X p (probeSupport X p V q s) /\
      forall A : Closeds X.left, forall inc : outside X A <= Max.max V U,
        forall u : PatchCycles X p A, representedIn (2*p) (outside X (probeSupport X p V q s))
          Top.top (patchPush X p A u) ->
        Exists fun z => matched p pos U V z (openHomologyMap (2*p) inc u) /\
          forall i, exteriorReading X p V (q i) U (K i) (gap i) z = 0 := by
  classical
  choose s good using fun i =>
    choose_levels X p pos U V (q i) (regular i) (K i) (compact i) (gap i)
  let L := fun i => levelFamily X p V (q i) (s i)
  let Z := probeSupport X p V q s
  have depth (t : Finset I) : codimAtLeast X p (t.sup L) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact fun _ h => False.elim h
    | @insert i t _ ih =>
      rw [Finset.sup_insert]
      exact fun z hz => Or.elim hz ((good i).1 z) (ih z)
  have dz : codimAtLeast X p Z := depth Finset.univ
  refine Exists.intro s (And.intro dz ?_)
  intro A inc u off
  refine Exists.elim ((refine_iff_image X p A Z dz u).mpr off.choose_spec) fun j hj =>
    Exists.elim hj fun w hw => ?_
  let B := Min.min V (outside X Z)
  have bv : B <= V := inf_le_left
  have take : outside X (Max.max A Z) <= Max.max B U := by
    intro y hy
    have away : Membership.mem (outside X Z) y :=
      And.intro trivial (fun h => hy.2 (Or.inr h))
    exact Or.elim (inc (j hy)) (fun mem => Or.inl (And.intro mem away)) Or.inr
  have eq : openHomologyMap (2*p) (j.trans inc) w = openHomologyMap (2*p) inc u :=
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) j inc) w).trans
      (congrArg (openHomologyMap (2*p) inc) hw)
  rw [<- eq]
  refine Exists.elim (simultaneous_match p pos U V B _ bv take w) fun z hz =>
    Exists.intro z (And.intro hz.1 ?_)
  intro i
  have le : L i <= Z := Finset.le_sup (Finset.mem_univ i)
  have avoid : B <= outside X (L i) :=
    fun _ hy => And.intro trivial (fun h => hy.2.2 (le h))
  exact (good i).2 B bv avoid z hz.2

set_option maxHeartbeats 1400000 in
include regular compact in
/-- The common kernel is tested before imposing a rank or a height
on the corrections. Different tuples can read different directions. -/
theorem joint_support (A : Closeds X.left) (deep : codimAtLeast X (p+1) A)
    (inc : outside X A <= Max.max V U) (v : AmbientClass X (2*p))
    (detect : forall z d, matched p pos U V z d ->
      (forall i, exteriorReading X p V (q i) U (K i) (gap i) z = 0) ->
      onUnion X p U V v d = 0) :
    Exists fun s : I -> Finset (ProbeSpace p) =>
      let Z := probeSupport X p V q s
      codimAtLeast X p Z /\
      Exists fun c : SupportedClass X (analyticSupport X Z) (2*p) =>
        AlgebraicGeometry.ComplexPoint.forgetSupport Rat X (analyticSupport X Z) (2*p) c = v := by
  refine Exists.elim (joint_measure X p pos U V q K regular compact gap) fun s hs =>
    Exists.intro s (And.intro hs.1 ?_)
  apply (supported_iff_off_periods X p _ v).mpr
  intro y off
  refine Exists.elim ((outside_homology_range X A (p+1) deep).1 (2*p) (by omega) y)
    fun u hu => ?_
  change patchPush X p A u = y at hu
  subst y
  refine Exists.elim (hs.2 A inc u off) fun z hz => ?_
  have zero := detect _ _ hz.1 hz.2
  let j : Max.max V U <= Top.top := le_top
  exact (congrArg (rationalPeriod X p v)
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) inc j) u)).trans zero

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- Any continuous change of coordinates on the target exterior is
allowed. Only the resulting map is compared to the given link. -/
theorem nonlinear_reading (r : ContinuousMap V (ProbeSpace p)) (D : Set (ProbeSpace p))
    (sep : forall a, Membership.mem D a ->
      Not (Membership.mem (closure (Set.range (overlapTuple X p V r U))) a))
    (g : LinkMap p U V) (L : Module.Dual Rat (Homology Rat (LinkSpace p) (2*p-1)))
    (H : Quiver.Hom (TopCat.of (Set.compl D)) (LinkSpace p))
    (close :
      let f := exteriorMap (overlapTuple X p V r U) D
        (fun y h => sep _ h (subset_closure (Set.mem_range_self y)))
      forall y, Norm.norm ((H (f y)).val - (g y).val) < Norm.norm (g y).val)
    (z : OpenGroup (2*p-1) (Min.min V U)) (zero : exteriorReading X p V r U D sep z = 0) :
    linkTest p U V g L z = 0 := by
  let f := exteriorMap (overlapTuple X p V r U) D
    (fun y h => sep _ h (subset_closure (Set.mem_range_self y)))
  have eq := link_stable p U V g (CategoryStruct.comp f H) close L
  rw [eq]
  have move := DFunLike.congr_fun (homologyMap_comp Rat (2*p-1) f H) z
  have hz : homologyMap Rat (2*p-1) f z = 0 := zero
  have vanish := (congrArg (homologyMap Rat (2*p-1) H) hz).trans (map_zero _)
  exact (congrArg L (move.trans vanish)).trans (map_zero L)

variable (e : Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int)))

def hasProbes : Prop :=
  Exists fun A : Closeds X.left => codimAtLeast X (p+1) A /\
    Exists fun U : Opens (TopCat.of (ComplexPoint X)) =>
    Exists fun V : Opens (TopCat.of (ComplexPoint X)) =>
      outside X A <= Max.max V U /\
      Exists fun m : Nat =>
      Exists fun q : Fin m -> ContinuousMap V (ProbeSpace p) =>
      Exists fun K : Fin m -> Set (ProbeSpace p) =>
      (forall i, fromSections X V p (q i)) /\ (forall i, IsCompact (K i)) /\
      Exists fun gap : forall i a, Membership.mem (K i) a ->
        Not (Membership.mem (closure (Set.range (overlapTuple X p V (q i) U))) a) =>
        forall z d, matched p pos U V z d ->
          (forall i, exteriorReading X p V (q i) U (K i) (gap i) z = 0) ->
          onUnion X p U V (reducedBetti X p pos e) d = 0

/-- A sum of readings is charged only on the same matched cycle.
No individual summand has to recover the whole period. -/
theorem probes_of_sum (A : Closeds X.left) (deep : codimAtLeast X (p+1) A)
    (inc : outside X A <= Max.max V U) {m : Nat}
    (r : Fin m -> ContinuousMap V (ProbeSpace p)) (D : Fin m -> Set (ProbeSpace p))
    (reg : forall i, fromSections X V p (r i)) (comp : forall i, IsCompact (D i))
    (sep : forall i a, Membership.mem (D i) a ->
      Not (Membership.mem (closure (Set.range (overlapTuple X p V (r i) U))) a))
    (g : Fin m -> LinkMap p U V)
    (L : Fin m -> Module.Dual Rat (Homology Rat (LinkSpace p) (2*p-1)))
    (H : forall i, Quiver.Hom (TopCat.of (Set.compl (D i))) (LinkSpace p))
    (close : forall i,
      let f := exteriorMap (overlapTuple X p V (r i) U) (D i)
        (fun y h => sep i _ h (subset_closure (Set.mem_range_self y)))
      forall y, Norm.norm ((H i (f y)).val - (g i y).val) < Norm.norm (g i y).val)
    (read : overlapReading p pos U V (onUnion X p U V (reducedBetti X p pos e))
      (Finset.univ.sum (fun i => linkTest p U V (g i) (L i)))) :
    hasProbes X p pos e := by
  refine Exists.intro A (And.intro deep (Exists.intro U (Exists.intro V (And.intro inc ?_))))
  refine Exists.intro m (Exists.intro r (Exists.intro D (And.intro reg
    (And.intro comp (Exists.intro sep ?_)))))
  intro z d hz zero
  rw [<- read _ _ hz, LinearMap.sum_apply]
  exact Finset.sum_eq_zero (fun i _ =>
    nonlinear_reading X p U V (r i) (D i) (sep i) (g i) (L i) (H i) (close i) z (zero i))

theorem probe_support (data : hasProbes X p pos e) :
    hasAlgebraicSupport X p (reducedBetti X p pos e) := by
  refine Exists.elim data fun A ha => Exists.elim ha.2 fun B hb =>
    Exists.elim hb fun C hc => Exists.elim hc.2 fun m hm =>
    Exists.elim hm fun r hr => Exists.elim hr fun D hd =>
    Exists.elim hd.2.2 fun sep detect => ?_
  refine Exists.elim (joint_support X p pos B C r D hd.1 hd.2.1 sep A ha.1 hc.1
    (reducedBetti X p pos e) detect) fun s hs => ?_
  exact Exists.intro (probeSupport X p C r s) hs

/-- Count independent residual directions recovered by entire families
of tests. Repeated probes, levels and witnesses get no extra credit. -/
def probeSpan : Submodule Rat (LinearMap.range (residualPeriods X p)) :=
  Submodule.span Rat {y | Exists fun d :
    Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int)) =>
      hasProbes X p pos d /\
      (residualPeriods X p).rangeRestrict
        (Subtype.mk (reducedBetti X p pos d) ((reduced_image X p pos _).mp
          (Exists.intro d rfl))) = y}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- The quotient class is determined by the old residual measurement.
All constructed directions lie in the kernel of that determination. -/
theorem probe_gap :
    missingRank X p + Module.finrank Rat (probeSpan X p pos) <=
      Module.finrank Rat (LinearMap.range (residualPeriods X p)) := by
  have dim := ambient_finite X p
  let R := residualPeriods X p
  let M := missingMap X p
  have onto : Function.Surjective R.rangeRestrict := by
    intro y
    refine Exists.elim y.property fun w hw => Exists.intro w (Subtype.ext hw)
  refine Exists.elim (R.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)) fun s hs => ?_
  let F := M.comp s
  have factors (w : hodgeClasses Rat X p) : F (R.rangeRestrict w) = M w := by
    let t := s (R.rangeRestrict w) - w
    have same : R (s (R.rangeRestrict w)) = R w :=
      congrArg Subtype.val (DFunLike.congr_fun hs (R.rangeRestrict w))
    have zero : residualPeriods X p t = 0 := by
      change R (s (R.rangeRestrict w) - w) = 0
      rw [map_sub, same, sub_self]
    have alg : Membership.mem (algebraicCycleClassSpan X p) t.val := by
      apply residual_zero_algebraic X p pos
      intro x hx
      let y : openResidual X p := Subtype.mk x (Submodule.subset_span hx)
      change residualPeriods X p t y = 0
      rw [zero]
      rfl
    have kill : M t = 0 := (Submodule.Quotient.mk_eq_zero _).mpr alg
    exact sub_eq_zero.mp ((map_sub M _ _).symm.trans kill)
  have same : LinearMap.range F = LinearMap.range M := by
    apply le_antisymm
    next => intro y hy; exact Exists.elim hy fun w hw => Exists.intro (s w) hw
    next =>
      intro y hy
      exact Exists.elim hy fun w hw => Exists.intro (R.rangeRestrict w) ((factors w).trans hw)
  have le : probeSpan X p pos <= LinearMap.ker F := by
    apply Submodule.span_le.mpr
    intro y hy
    refine Exists.elim hy fun d hd => ?_
    apply LinearMap.mem_ker.mpr
    rw [<- hd.2, factors]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (algebraic_of_closed_support X p _ (probe_support X p pos d hd.1))
  have bal := LinearMap.finrank_range_add_finrank_ker F
  rw [same] at bal
  exact (Nat.add_le_add (Nat.le_refl (missingRank X p)) (Submodule.finrank_mono le)).trans bal.le

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem probe_repair (data : hasProbes X p pos e)
    (x : PeriodDomain X p) (miss : unobserved X p x)
    (one : rationalPeriod X p (reducedBetti X p pos e) x = 1) :
    scalarRepair X p x /\ patchSaving X p x /\
    missingRank X p + 1 <= Module.finrank Rat (LinearMap.range (residualPeriods X p)) := by
  have dim := ambient_finite X p
  let v := reducedBetti X p pos e
  let w : hodgeClasses Rat X p := Subtype.mk v ((reduced_image X p pos v).mp (Exists.intro e rfl))
  let R := residualPeriods X p
  have mem : Membership.mem (probeSpan X p pos) (R.rangeRestrict w) :=
    Submodule.subset_span (Exists.intro e (And.intro data rfl))
  let t : probeSpan X p pos := Subtype.mk (R.rangeRestrict w) mem
  have nz : Not (t = 0) := by
    intro eq
    have e1 : R.rangeRestrict w = 0 := congrArg Subtype.val eq
    have h : R w = 0 := congrArg Subtype.val e1
    let y : openResidual X p := Subtype.mk x (Submodule.subset_span miss)
    have kill : rationalPeriod X p v x = 0 := DFunLike.congr_fun h y
    exact one_ne_zero (one.symm.trans kill)
  have yes : 0 < Module.finrank Rat (probeSpan X p pos) :=
    (Module.finrank_pos_iff_exists_ne_zero (R := Rat) (M := probeSpan X p pos)).mpr
      (Exists.intro t nz)
  refine Exists.elim (probe_support X p pos e data) fun Z hz => ?_
  have no : Not (representedIn (2*p) (outside X Z) Top.top x) :=
    fun out => one_ne_zero (one.symm.trans ((supported_iff_off_periods X p Z v).mp hz.2 x out))
  refine Exists.elim (detect_inside X p Z hz.1 x no) fun z hw =>
    Exists.elim hw.2 fun h hit => ?_
  have pay := (price_component X p x z h hit).2
  exact And.intro pay (And.intro (scalarRepair.saving X p x pay)
    ((Nat.add_le_add (Nat.le_refl (missingRank X p))
      (show 1 <= Module.finrank Rat (probeSpan X p pos) from yes)).trans (probe_gap X p pos)))

theorem hodge_of_probes (supply :
    forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
      (k : Nat) (hk : 0 < k), k < dim Y.left ->
      forall (d : Hypercohomology Y (reducedForms Y k) ((2*k : Nat) - (1 : Int)))
        (x : PeriodDomain Y k), silentObserver Y k hk x ->
        rationalPeriod Y k (reducedBetti Y k hk d) x = 1 -> hasProbes Y k hk d) :
    HodgeConjecture := by
  apply hodge_iff_silent.mpr
  intro Y _ _ _ k hk inside d x hx one
  exact (probe_repair Y k hk d (supply Y k hk inside d x hx one) x hx.1 one).2.1

end
end LegendreTensor.Hodge
