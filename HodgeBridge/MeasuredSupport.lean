/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LevelTests

/-!
# A measured boundary supplies a component for the original observer
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (pos : 0 < p)

section Measured

variable (U V : Opens (TopCat.of (ComplexPoint X)))
    (q : ContinuousMap V (ProbeSpace p)) (K : Set (ProbeSpace p))
    (gap : forall a, Membership.mem K a ->
      Not (Membership.mem (closure (Set.range (overlapTuple X p V q U))) a))

set_option maxHeartbeats 1000000 in
/-- Even the prescribed lift has a matching boundary invisible to the
exterior measurement if its ambient class avoids the selected levels. -/
theorem level_lifts (levels : forall i, closedLevels X V (fun y => q y i))
    (compact : IsCompact K) :
    Exists fun s : Finset (ProbeSpace p) =>
      codimAtLeast X p (levelFamily X p V q s) /\
      forall A : Closeds X.left, forall inc : outside X A <= Max.max V U,
        forall u : PatchCycles X p A, representedIn (2*p) (outside X (levelFamily X p V q s))
          Top.top (patchPush X p A u) ->
        Exists fun z => matched p pos U V z (openHomologyMap (2*p) inc u) /\
          exteriorReading X p V q U K gap z = 0 := by
  refine Exists.elim (level_tests X p V q U K gap pos levels compact) fun s hs =>
    Exists.intro s (And.intro hs.1 ?_)
  intro A inc u off
  let Z := levelFamily X p V q s
  refine Exists.elim ((refine_iff_image X p A Z hs.1 u).mpr off.choose_spec) fun i hi =>
    Exists.elim hi fun w hw => ?_
  have sub : outside X (Max.max A Z) <= outside X Z :=
    fun _ hy => And.intro trivial (fun bad => hy.2 (Or.inr bad))
  have eq : openHomologyMap (2*p) (i.trans inc) w = openHomologyMap (2*p) inc u :=
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) i inc) w).trans
      (congrArg (openHomologyMap (2*p) inc) hw)
  rw [<- eq]
  exact hs.2 _ (i.trans inc) sub w

set_option maxHeartbeats 1000000 in
/-- A class whose matched periods vanish on the kernel of this
measurement is supported on the actual union of level closures. -/
theorem measured_support (levels : forall i, closedLevels X V (fun y => q y i))
    (compact : IsCompact K) (A : Closeds X.left) (deep : codimAtLeast X (p+1) A)
    (inc : outside X A <= Max.max V U) (v : AmbientClass X (2*p))
    (detect : forall z d, matched p pos U V z d ->
      exteriorReading X p V q U K gap z = 0 -> onUnion X p U V v d = 0) :
    Exists fun s : Finset (ProbeSpace p) =>
      let Z := levelFamily X p V q s
      codimAtLeast X p Z /\
      Exists fun c : SupportedClass X (analyticSupport X Z) (2*p) =>
        AlgebraicGeometry.ComplexPoint.forgetSupport Rat X (analyticSupport X Z) (2*p) c = v := by
  refine Exists.elim (level_lifts X p pos U V q K gap levels compact) fun s hs =>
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

end Measured

/-- Only the specified lift of this input must have a nonzero exterior
measurement. The domain of this lift can omit an arbitrary closed set. -/
def measured (x : PeriodDomain X p) : Prop :=
  Exists fun A : Closeds X.left => Exists fun u : PatchCycles X p A =>
    patchPush X p A u = x /\
    Exists fun U : Opens (TopCat.of (ComplexPoint X)) =>
    Exists fun V : Opens (TopCat.of (ComplexPoint X)) =>
    Exists fun inc : outside X A <= Max.max V U =>
    Exists fun q : ContinuousMap V (ProbeSpace p) =>
      (forall i, closedLevels X V (fun y => q y i)) /\
      Exists fun K : Set (ProbeSpace p) => IsCompact K /\
        Exists fun gap : forall a, Membership.mem K a ->
          Not (Membership.mem (closure (Set.range (overlapTuple X p V q U))) a) =>
          forall z, matched p pos U V z (openHomologyMap (2*p) inc u) ->
            Not (exteriorReading X p V q U K gap z = 0)

set_option maxHeartbeats 1600000 in
/-- Test the actual component on the original observer, and normalize. -/
theorem measured_repair (x : PeriodDomain X p) (seen : measured X p pos x) :
    (Exists fun z : X.left => Exists fun h : Order.coheight z = p =>
      Not (componentPeriod X p z h x = 0) /\
      rationalPeriod X p (HSMul.hSMul (Inv.inv (componentPeriod X p z h x))
        (cycleComponentSheafClass X z h)) x = 1) /\
    scalarRepair X p x /\ patchSaving X p x := by
  refine Exists.elim seen fun A ha => Exists.elim ha fun u hu =>
    Exists.elim hu.2 fun U hU => Exists.elim hU fun V hV =>
    Exists.elim hV fun inc hi => Exists.elim hi fun q hq =>
    Exists.elim hq.2 fun K hk => Exists.elim hk.2 fun gap test =>
    Exists.elim (level_lifts X p pos U V q K gap hq.1 hk.1) fun s hs => ?_
  have no : Not (representedIn (2*p) (outside X (levelFamily X p V q s)) Top.top x) := by
    intro off
    rw [<- hu.1] at off
    exact Exists.elim (hs.2 A inc u off) (fun z hz => test z hz.1 hz.2)
  refine Exists.elim (detect_inside X p _ hs.1 x no) fun z hz => Exists.elim hz.2 fun h hit => ?_
  have pay := price_component X p x z h hit
  exact And.intro (Exists.intro z (Exists.intro h (And.intro hit pay.1)))
    (And.intro pay.2 (scalarRepair.saving X p x pay.2))

def silentObserver (x : PeriodDomain X p) : Prop :=
  unobserved X p x /\ Not (measured X p pos x)

def silentSpan : Submodule Rat (PeriodDomain X p) :=
  Submodule.span Rat {x | silentObserver X p pos x}

def silentPeriods :=
  (silentSpan X p pos).subtype.dualMap.comp
    ((rationalPeriod X p).comp (hodgeClasses Rat X p).subtype)

theorem silent_algebraic (v : AmbientClass X (2*p))
    (zero : forall y, silentObserver X p pos y -> rationalPeriod X p v y = 0) :
    Membership.mem (algebraicCycleClassSpan X p) v := by
  apply (algebraic_iff_lift_tests X p v).mpr
  intro y lift
  apply zero
  constructor
  next =>
    by_contra no
    exact (patchSaving_iff X p y).mp (open_saving X p pos y no).2 lift
  next => exact fun h => (patchSaving_iff X p y).mp (measured_repair X p pos y h).2.2 lift

private theorem budget_order {a b c d h : Nat}
    (ab : a + b = h) (cd : c + d = h) (le : b <= d) :
    c <= a /\ (b < d -> c + 1 <= a) := by omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private theorem ker_order :
    LinearMap.ker (residualPeriods X p) <= LinearMap.ker (silentPeriods X p pos) /\
    LinearMap.ker (silentPeriods X p pos) <= LinearMap.ker (missingMap X p) := by
  constructor
  next =>
    have incl : silentSpan X p pos <= openResidual X p :=
      Submodule.span_le.mpr (fun _ h => Submodule.subset_span h.1)
    intro v hv
    change residualPeriods X p v = 0 at hv
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun hv (Subtype.mk z.val (incl z.property))
  next =>
    intro v hv
    change silentPeriods X p pos v = 0 at hv
    apply LinearMap.mem_ker.mpr
    change (algebraicCycleClassSpan X p).mkQ v.val = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply silent_algebraic X p pos
    intro z hz
    let y : silentSpan X p pos := Subtype.mk z (Submodule.subset_span hz)
    change silentPeriods X p pos v y = 0
    rw [hv]
    rfl

theorem measured_gap (g : FiltrationForm X p) (good : detectsFiltration X p g) :
    (jointRank X p g : Int) - scalarRank X p g <=
        (Module.finrank Rat (LinearMap.range (silentPeriods X p pos)) : Int) /\
      Module.finrank Rat (LinearMap.range (silentPeriods X p pos)) <=
        Module.finrank Rat (LinearMap.range (residualPeriods X p)) := by
  have dim := ambient_finite X p
  rw [missing_rank_eq X p g good]
  have k := ker_order X p pos
  have eq := LinearMap.finrank_range_add_finrank_ker (silentPeriods X p pos)
  exact And.intro (Int.ofNat_le.mpr (budget_order eq
    (LinearMap.finrank_range_add_finrank_ker (missingMap X p))
    (Submodule.finrank_mono k.2)).1)
    (budget_order (LinearMap.finrank_range_add_finrank_ker (residualPeriods X p)) eq
      (Submodule.finrank_mono k.1)).1


set_option maxHeartbeats 900000 in
private theorem rescale_measured (a : Rat) (nz : Not (a = 0))
    (x : PeriodDomain X p) (h : measured X p pos x) :
    measured X p pos (HSMul.hSMul a x) := by
  refine Exists.elim h fun A ha => Exists.elim ha fun u hu =>
    Exists.elim hu.2 fun U hU => Exists.elim hU fun V hV =>
    Exists.elim hV fun inc hi => Exists.elim hi fun q hq =>
    Exists.elim hq.2 fun K hk => Exists.elim hk.2 fun gap test => ?_
  refine Exists.intro A (Exists.intro (HSMul.hSMul a u) (And.intro ?_ ?_))
  next => rw [map_smul, hu.1]
  refine Exists.intro U (Exists.intro V (Exists.intro inc (Exists.intro q (And.intro hq.1
    (Exists.intro K (And.intro hk.1 (Exists.intro gap ?_)))))))
  intro z hz zero
  apply test (HSMul.hSMul (Inv.inv a) z)
  next =>
    refine Exists.elim hz fun b hb => Exists.intro (HSMul.hSMul (Inv.inv a) b) (And.intro ?_ ?_)
    next =>
      rw [map_smul, hb.1]
      rfl
    next =>
      rw [map_smul, hb.2]
      let J := openHomologyMap (2*p) inc
      let P := nestedPair (show U <= Max.max V U from le_sup_right)
      let F := (relativeHomologyProjection Rat P (2*p)).hom
      have e : HSMul.hSMul (Inv.inv a) (J (HSMul.hSMul a u)) = J u := by
        rw [map_smul, smul_smul, (isUnit_iff_ne_zero.mpr nz).inv_mul_cancel, one_smul]
      exact (map_smul F (Inv.inv a) (J (HSMul.hSMul a u))).symm.trans (congrArg F e)
  next => rw [map_smul, zero, smul_zero]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- Different readings can be chosen for different observers. They only
have to detect the unit slice of this one reduced class. -/
theorem measured_cut
    (e : Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int)))
    (x : PeriodDomain X p) (miss : unobserved X p x)
    (one : rationalPeriod X p (reducedBetti X p pos e) x = 1)
    (test : forall y, unobserved X p y ->
      rationalPeriod X p (reducedBetti X p pos e) y = 1 -> measured X p pos y) :
    Membership.mem (algebraicCycleClassSpan X p) (reducedBetti X p pos e) /\
    scalarRepair X p x /\ patchSaving X p x /\
    Module.finrank Rat (LinearMap.range (silentPeriods X p pos)) + 1 <=
      Module.finrank Rat (LinearMap.range (residualPeriods X p)) := by
  have dim := ambient_finite X p
  let v := reducedBetti X p pos e
  have zero (z) (hz : silentObserver X p pos z) : rationalPeriod X p v z = 0 := by
    by_contra nz
    let a := Inv.inv (rationalPeriod X p v z)
    have unit : rationalPeriod X p v (HSMul.hSMul a z) = 1 := by
      rw [map_smul, smul_eq_mul]
      exact (isUnit_iff_ne_zero.mpr nz).inv_mul_cancel
    have scale (c : Rat) : unobserved X p z -> unobserved X p (HSMul.hSMul c z) := by
      intro h
      refine And.intro ((pushKernel X p).smul_mem _ h.1) ?_
      intro A Y _ _ _ f top u hu
      by_cases hc : c = 0
      next => rw [hc, zero_smul] at hu; exact open_push_zero X p A f pos top u hu
      next =>
        have eq : patchPush X p A (HSMul.hSMul (Inv.inv c) u) = z := by
          rw [map_smul, hu, smul_smul, (isUnit_iff_ne_zero.mpr hc).inv_mul_cancel, one_smul]
        have kill := h.2 A Y f top _ eq
        rw [map_smul] at kill
        exact (smul_eq_zero.mp kill).resolve_left (inv_ne_zero hc)
    have see := test _ (scale a hz.1) unit
    apply hz.2
    have yes := rescale_measured X p pos _ nz _ see
    unfold a at yes
    rw [smul_smul, (isUnit_iff_ne_zero.mpr nz).mul_inv_cancel, one_smul] at yes
    exact yes
  have alg := silent_algebraic X p pos v zero
  have hit := measured_repair X p pos x (test x miss one)
  refine And.intro alg (And.intro hit.2.1 (And.intro hit.2.2 ?_))
  let w : hodgeClasses Rat X p := Subtype.mk v ((reduced_image X p pos v).mp (Exists.intro e rfl))
  have in_ker : Membership.mem (LinearMap.ker (silentPeriods X p pos)) w := by
    have le : silentSpan X p pos <= LinearMap.ker (rationalPeriod X p v) :=
      Submodule.span_le.mpr (fun z hz => zero z hz)
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    exact LinearMap.mem_ker.mp (le z.property)
  have strict : LinearMap.ker (residualPeriods X p) < LinearMap.ker (silentPeriods X p pos) := by
    apply lt_of_le_not_ge (ker_order X p pos).1
    intro back
    have hw : residualPeriods X p w = 0 := LinearMap.mem_ker.mp (back in_ker)
    let y : openResidual X p := Subtype.mk x (Submodule.subset_span miss)
    exact one_ne_zero (one.symm.trans (DFunLike.congr_fun hw y))
  have lt := Submodule.finrank_lt_finrank_of_lt strict
  exact (budget_order (LinearMap.finrank_range_add_finrank_ker (residualPeriods X p))
    (LinearMap.finrank_range_add_finrank_ker (silentPeriods X p pos))
    lt.le).2 lt

theorem hodge_iff_silent :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (hp : 0 < q), q < dim Y.left ->
        forall (e : Hypercohomology Y (reducedForms Y q) ((2*q : Nat) - (1 : Int)))
          (x : PeriodDomain Y q), silentObserver Y q hp x ->
          rationalPeriod Y q (reducedBetti Y q hp e) x = 1 -> patchSaving Y q x := by
  rw [hodge_iff_unobserved]
  constructor
  next => intro all Y _ _ _ q hp inside e x hx; exact all Y q hp inside e x hx.1
  next =>
    intro test Y _ _ _ q hp inside e x hx one
    by_cases h : measured Y q hp x
    next => exact (measured_repair Y q hp x h).2.2
    next => exact test Y q hp inside e x (And.intro hx h) one

end
end LegendreTensor.Hodge
