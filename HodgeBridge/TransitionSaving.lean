/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Topology.Separation.CompletelyRegular
import TransitionSelection

/-!
# Exact cost of a supported transition
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

/-- Cost of the actual scalar correction, including the raw log margin. -/
def scalarRepair (x : PeriodDomain X p) : Prop :=
  let C := (1 : Matrix (Fin 1) (Fin 1) Rat)
  let I := (1 : Matrix (Fin 1) (Fin 1) Real)
  let Z := (0 : Matrix (Fin 1) (Fin 1) Real)
  let G := (0 : Matrix (Fin 1) (Fin 1) Real)
  (forall i j, localReading X p x (C i j)) /\
    (I - (C.map (fun r => (r : Real)) + (Z + G))).frobeniusSq = 0 /\
    I.rank = Z.rank + 1 /\ Z.rank = 0 /\
    (1 : Real) * ((1 * Real.log 2 - Real.log 2) * (1-0^2) +
      Real.log 2 - Real.log (1+0)) - (0+1) * Z.rank * Real.log 2 = Real.log 2 /\
    0 < Real.log 2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- Use a single irreducible component. The scalar is the reciprocal of
its observed rational period. No choice of an additional cycle is needed. -/
theorem price_component (x : PeriodDomain X p) (z : X.left) (h : Order.coheight z = p)
    (hit : Not (componentPeriod X p z h x = 0)) :
    rationalPeriod X p (HSMul.hSMul (Inv.inv (componentPeriod X p z h x))
      (cycleComponentSheafClass X z h)) x = 1 /\ scalarRepair X p x := by
  let a := Inv.inv (componentPeriod X p z h x)
  let v := HSMul.hSMul a (cycleComponentSheafClass X z h)
  have mem : Membership.mem (algebraicCycleClassSpan X p) v := by
    apply Submodule.smul_mem
    unfold algebraicCycleClassSpan
    refine (le_sSup (a := Submodule.span Rat {cycleComponentSheafClass X z h}) ?_) ?_
    next => exact Exists.intro z (Exists.intro h rfl)
    next => exact Submodule.subset_span (Set.mem_singleton _)
  have unit : rationalPeriod X p v x = 1 := by
    unfold v
    rw [map_smul, LinearMap.smul_apply, rationalPeriod_component, smul_eq_mul]
    exact (isUnit_iff_ne_zero.mpr hit).inv_mul_cancel
  refine And.intro unit ?_
  unfold scalarRepair
  dsimp only
  refine And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro Matrix.rank_zero (And.intro ?_ (Real.log_pos (by norm_num))))))
  next =>
    intro i j
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]
    exact (localReading_iff X p x 1).mpr (Exists.intro (Subtype.mk v mem) unit)
  next =>
    have same : (1 : Matrix (Fin 1) (Fin 1) Rat).map (fun r => (r : Real)) = 1 := by
      ext i j
      rw [Subsingleton.elim i j, Matrix.map_apply, Matrix.one_apply_eq,
        Matrix.one_apply_eq, Rat.cast_one]
    rw [same]
    simp [Matrix.frobeniusSq]
  next => rw [Matrix.rank_zero, Matrix.rank_one, Fintype.card_fin]
  next => simp [Matrix.rank_zero]

theorem scalarRepair.saving (x : PeriodDomain X p) (bill : scalarRepair X p x) :
    patchSaving X p x := by
  refine Exists.intro 1 (And.intro (by decide) (Exists.intro 1 (Exists.intro 0
    (Exists.intro 0 (Exists.intro 2 (Exists.intro 0 (Exists.intro 1 (Exists.intro 0 ?_))))))))
  refine And.intro bill.1 (And.intro (by decide) (And.intro (by decide)
    (And.intro le_rfl (And.intro zero_lt_one ?_))))
  refine And.intro (fun _ _ => Exists.intro 0 (by simp))
    (And.intro (fun _ _ => Exists.intro 0 (by simp)) (And.intro ?_ ?_))
  next => rw [bill.2.1]; simp
  next =>
    apply sub_pos.mp
    simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using
      (show 0 < (1 : Real) * ((1 * Real.log 2 - Real.log 2) * (1-0^2) +
          Real.log 2 - Real.log (1+0)) -
          (0+1) * (0 : Matrix (Fin 1) (Fin 1) Real).rank * Real.log 2 from
        (bill.2.2.2.2.2.trans_eq bill.2.2.2.2.1.symm))

variable {Y : CycleBase} [IsIntegral Y.left] [Smooth Y.hom]
    (f : Quiver.Hom X Y) [Flat f.left] (U V : Opens (TopCat.of (ComplexPoint X)))

/-- The price includes a bound on the number of closed fibers used for
the whole class. One component in their union suffices for the given x. -/
def fiberRepair (v : AmbientClass X (2*p)) (x : PeriodDomain X p) : Prop :=
  Exists fun D : Opens (TopCat.of (ComplexPoint X)) =>
  Exists fun isolated : _root_.IsDiscrete (omitted X f D) =>
    let Z := defectFibers X f D isolated
    U <= D /\
    (omitted X f D).ncard + Module.finrank Rat (reaching X p U) <=
      Module.finrank Rat (PeriodDomain X p) /\
    dim Y.left = p /\ codimAtLeast X p Z /\
    (Exists fun c : SupportedClass X (analyticSupport X Z) (2*p) =>
      AlgebraicGeometry.ComplexPoint.forgetSupport Rat X (analyticSupport X Z) (2*p) c = v) /\
    (Exists fun z : X.left => Membership.mem (Z : Set X.left) z /\
      Exists fun h : Order.coheight z = p =>
      Not (componentPeriod X p z h x = 0) /\
      rationalPeriod X p (HSMul.hSMul (Inv.inv (componentPeriod X p z h x))
        (cycleComponentSheafClass X z h)) x = 1)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
theorem support_from_open [IsProjective Y.hom] (large : p <= dim Y.left)
    (thin : IsTotallyDisconnected (omitted X f U))
    (v : AmbientClass X (2*p)) (x : PeriodDomain X p) (one : rationalPeriod X p v x = 1)
    (zero : forall y : PeriodDomain X p, representedIn (2*p) U Top.top y ->
      rationalPeriod X p v y = 0) :
    fiberRepair X p f U v x /\ scalarRepair X p x /\ patchSaving X p x := by
  refine Exists.elim (select_fibers X p f U thin) fun D hd => ?_
  have isolated := hd.2.1.isDiscrete
  have quiet (y : PeriodDomain X p) (hy : representedIn (2*p) D Top.top y) :
      rationalPeriod X p v y = 0 := by
    apply zero
    rw [<- mem_reaching, <- hd.2.2.1, mem_reaching]
    exact hy
  have result := fiber_witness X p f D large isolated v quiet x one
  have depth := defect_depth X f D isolated
  rw [result.1] at depth
  refine Exists.elim result.2 fun z hz => Exists.elim hz.2 fun h hit => ?_
  have pay := price_component X p x z h hit
  refine And.intro ?_ (And.intro pay.2 (scalarRepair.saving X p x pay.2))
  refine Exists.intro D (Exists.intro isolated ?_)
  dsimp only
  refine And.intro hd.1 (And.intro hd.2.2.2 (And.intro result.1 (And.intro depth ?_)))
  refine And.intro (fibers_carry X p f D isolated v quiet) ?_
  exact Exists.intro z (And.intro hz.1 (Exists.intro h (And.intro hit pay.1)))

/-- Start with an analytic boundary and a reading on the actual overlap.
No input cycle, vanishing on a Zariski open or matrix saving is assumed. -/
theorem transition_saving [IsProjective Y.hom] (pos : 0 < p) (large : p <= dim Y.left)
    (thin : IsTotallyDisconnected (omitted X f U))
    (e : Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int)))
    (x : PeriodDomain X p) (one : rationalPeriod X p (reducedBetti X p pos e) x = 1)
    (b : Module.Dual Rat (OpenGroup (2*p-1) (Min.min V U)))
    (read : overlapReading p pos U V (onUnion X p U V (reducedBetti X p pos e)) b) :
    fiberRepair X p f U (reducedBetti X p pos e) x /\
      scalarRepair X p x /\ patchSaving X p x :=
  support_from_open X p f U large thin _ x one
    (from_first_zero X p U V pos _ b read)

private theorem strict_budget {j s h i : Nat}
    (eq : (j : Int) - s = (h : Int) - i) (pos : 0 < i) :
    j+1 <= s+h /\ (h <= 1 -> j <= s) := by omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
/-- A normalized transition captured on the selected fibers removes at
least one dimension from the a priori bound by the full Hodge dimension.
If that dimension is one, this closes the inclusion on the entire input. -/
theorem transition_gap [IsProjective Y.hom] (pos : 0 < p) (large : p <= dim Y.left)
    (thin : IsTotallyDisconnected (omitted X f U))
    (e : Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int)))
    (x : PeriodDomain X p) (one : rationalPeriod X p (reducedBetti X p pos e) x = 1)
    (b : Module.Dual Rat (OpenGroup (2*p-1) (Min.min V U)))
    (read : overlapReading p pos U V (onUnion X p U V (reducedBetti X p pos e)) b) :
    patchSaving X p x /\
      (forall g, detectsFiltration X p g ->
        jointRank X p g + 1 <= scalarRank X p g + Module.finrank Rat (hodgeClasses Rat X p)) /\
      (Module.finrank Rat (hodgeClasses Rat X p) <= 1 ->
        hodgeClasses Rat X p <= algebraicCycleClassSpan X p) := by
  have rc := transition_saving X p f U V pos large thin e x one b read
  refine Exists.elim rc.1 fun D hd => Exists.elim hd fun isolated bill => ?_
  let v := reducedBetti X p pos e
  have alg : Membership.mem (algebraicCycleClassSpan X p) v :=
    algebraic_of_closed_support X p v (Exists.intro (defectFibers X f D isolated)
      (And.intro bill.2.2.2.1 bill.2.2.2.2.1))
  have hv : Membership.mem (capturedHodge X p) v :=
    And.intro ((reduced_image X p pos v).mp (Exists.intro e rfl)) alg
  have nz : Not (v = 0) := by
    intro eq
    change rationalPeriod X p v x = 1 at one
    rw [eq, map_zero, LinearMap.zero_apply] at one
    exact zero_ne_one one
  have nt : Nontrivial (capturedHodge X p) :=
    Nontrivial.mk (Exists.intro (Subtype.mk v hv) (Exists.intro 0
      (fun eq => nz (congrArg Subtype.val eq))))
  have finite := ambient_finite X p
  have cut : 0 < Module.finrank Rat (capturedHodge X p) :=
    (Module.finrank_pos_iff_of_free Rat (capturedHodge X p)).mpr nt
  refine And.intro rc.2.2 (And.intro ?_ ?_)
  next =>
    intro g good
    exact (strict_budget (detector_gap X p g good) cut).1
  next =>
    intro low
    refine Exists.elim (detector_exists X p) fun g good => ?_
    exact (rank_test_iff X p g good).mp ((strict_budget (detector_gap X p g good) cut).2 low)

/-- On a contractible first patch there is no transition hypothesis to
supply. The remaining input is a countable set of exceptional values. -/
theorem contractible_saving [IsProjective Y.hom] [ContractibleSpace U] (pos : 0 < p)
    (large : p <= dim Y.left) (few : (omitted X f U).Countable)
    (e : Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int)))
    (x : PeriodDomain X p) (one : rationalPeriod X p (reducedBetti X p pos e) x = 1) :
    fiberRepair X p f U (reducedBetti X p pos e) x /\
      scalarRepair X p x /\ patchSaving X p x := by
  apply support_from_open X p f U large few.isTotallyDisconnected _ x one
  intro y hy
  refine Exists.elim hy fun _ hu => Exists.elim hu fun u eq => ?_
  have ex := singularChainComplex_exactAt_of_contractible Rat (TopCat.of U)
    (2*p) (by omega)
  have z : Limits.IsZero (Homology Rat (TopCat.of U) (2*p)) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ex
  have zero : u = 0 := (ModuleCat.isZero_iff_subsingleton.mp z).elim _ _
  rw [<- eq, zero, map_zero]
  exact map_zero (rationalPeriod X p (reducedBetti X p pos e))

open scoped Classical

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
/-- Apply the repair to the original minimum patch family. Removing
any one label gives a candidate first patch, on the same observer.
Its overlap reading is already supplied by the finite witness. -/
theorem finite_transition_saving [IsProjective Y.hom]
    (pos : 0 < p) (large : p <= dim Y.left)
    (A : Closeds X.left) (z : X.left)
    (c : RelativeCohomology Rat (stratumPair X A z) (2*p))
    (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (witness : finiteWitness X p A z c pos v.val x) :
    Exists fun s : Finset (Label X p A z c) => 2 <= s.card /\
      (forall t : Finset (Label X p A z c), t.card < s.card ->
        forall d, onOpen X p A v.val (openHomologyMap (2*p)
          (patches_le (away_le X A z) (piece_le X p A z c) t) d) = 0) /\
      forall i, Membership.mem s i ->
        let W := addPatches (away X A z) (piece X p A z c) (s.erase i)
        IsTotallyDisconnected (omitted X f W) ->
        fiberRepair X p f W v.val x /\ scalarRepair X p x /\ patchSaving X p x := by
  refine Exists.elim ((reduced_image X p pos v.val).mpr v.property) fun e he => ?_
  refine Exists.elim witness.2 fun u hu => Exists.elim hu.2 fun s hs =>
    Exists.intro s (And.intro hs.1 (And.intro hs.2.1 ?_))
  intro i hi W thin
  let T := piece X p A z c i
  let hw := patches_le (away_le X A z) (piece_le X p A z c) (s.erase i)
  let ht := piece_le X p A z c i
  let le : Max.max T W <= outside X A := sup_le ht hw
  refine Exists.elim (hs.2.2 i hi) fun b hb => ?_
  have read : overlapReading p pos W T (onUnion X p W T v.val) b := by
    intro a d h
    have eq : openHomologyMap (2*p) (show Max.max T W <= Top.top from le_top) d =
        patchPush X p A (openHomologyMap (2*p) le d) :=
      DFunLike.congr_fun (openHomologyMap_comp (2*p) le
        (show outside X A <= Top.top from le_top)) d
    exact (hb.1 a d h).trans (congrArg (rationalPeriod X p v.val) eq.symm)
  have unit := witness.1
  rw [<- he] at unit read
  rw [<- he]
  exact transition_saving X p f W T pos large thin e x unit b read

end
end LegendreTensor.Hodge
