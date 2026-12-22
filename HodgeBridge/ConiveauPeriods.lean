/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CleanBoundary
import CoherentPeriods

/-!
# A one-dimensional drop on the first stalled stratum
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

variable (p r : Nat)

/-- Lose any one dimension in the image from the open. -/
def deeperDrop (A : Closeds X.left) : Prop :=
  Exists fun D => codimAtLeast X (r+1) D /\
    Module.finrank Rat (outsideImage X p (Max.max A D)) <
      Module.finrank Rat (outsideImage X p A)

theorem drop_iff_unstable (A : Closeds X.left) :
    deeperDrop X p r A <-> Not (stableBelow X p r A) := by
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  constructor
  next =>
    intro h stable
    refine Exists.elim h fun D hd => ?_
    have eq := le_antisymm (stable D hd.1) (outsideImage_anti X p le_sup_left)
    exact (ne_of_lt hd.2) (congrArg (fun W : Submodule Rat (PeriodDomain X p) =>
      Module.finrank Rat W) eq.symm)
  next =>
    intro no
    by_contra miss
    apply no
    intro D hd
    have lower : Module.finrank Rat (outsideImage X p A) <=
        Module.finrank Rat (outsideImage X p (Max.max A D)) :=
      le_of_not_gt fun h => miss (Exists.intro D (And.intro hd h))
    exact (Submodule.eq_of_le_of_finrank_le (outsideImage_anti X p le_sup_left) lower).ge

/-- Choose the lattice around the specified observer, preserving its
unit period. The splitting adapts the basis in unit_period_obstruction. -/
theorem stratum_basis (v : hodgeClasses Rat X p) (a : PeriodDomain X p)
    (one : rationalPeriod X p v.val a = 1) :
    Exists fun n : Nat =>
    Exists fun A : Module.Basis (Sum Unit (Fin n)) Rat (PeriodDomain X p) =>
      integralPeriods X p A v.val /\ A (Sum.inl ()) = a := by
  let F := rationalPeriod X p v.val
  let K := LinearMap.ker F
  let g := (LinearMap.toSpanSingleton Rat _ a).coprod K.subtype
  have raw (x : Prod Rat K) : g x = HSMul.hSMul x.1 a + x.2.val := by
    simp only [g, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, Submodule.subtype_apply]
  have coord (x : Prod Rat K) : F (g x) = x.1 := by
    rw [raw, map_add, map_smul, smul_eq_mul, show F a = 1 from one,
      LinearMap.mem_ker.mp x.2.property, mul_one, add_zero]
  have bij : Function.Bijective g := by
    constructor
    next =>
      intro x y eq
      have first := (coord x).symm.trans ((congrArg F eq).trans (coord y))
      rw [raw, raw, first] at eq
      exact Prod.ext first (Subtype.ext (add_left_cancel eq))
    next =>
      intro y
      have mem : Membership.mem K (y - HSMul.hSMul (F y) a) := by
        apply LinearMap.mem_ker.mpr
        rw [map_sub, map_smul, smul_eq_mul, show F a = 1 from one, mul_one, sub_self]
      refine Exists.intro (Prod.mk (F y) (Subtype.mk _ mem)) ?_
      rw [raw]
      change HSMul.hSMul (F y) a + (y - HSMul.hSMul (F y) a) = y
      rw [add_comm, sub_add_cancel]
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let U := Module.Basis.singleton Unit Rat
  let V := Module.finBasis Rat K
  let A := (U.prod V).map (LinearEquiv.ofBijective g bij)
  have head : A (Sum.inl ()) = a := by
    simp only [A, Module.Basis.map_apply, LinearEquiv.ofBijective_apply, Module.Basis.prod_apply,
      Sum.elim_inl, Function.comp_apply, raw, U, Module.Basis.singleton_apply]
    change HSMul.hSMul (1:Rat) a + (0 : K).val = a
    rw [one_smul, Submodule.coe_zero, add_zero]
  have int : integralPeriods X p A v.val := by
    intro x hx
    change Membership.mem (Submodule.span Int (Set.range A)) x at hx
    change Exists fun z : Int => F x = z
    induction hx using Submodule.span_induction with
    | mem y hy =>
      refine Exists.elim hy (fun i hi => ?_)
      rw [<- hi]
      cases i with
      | inl i =>
        cases i
        exact Exists.intro 1 (by rw [head, show F a = 1 from one, Int.cast_one])
      | inr i =>
        refine Exists.intro 0 ?_
        simp only [A, Module.Basis.map_apply, LinearEquiv.ofBijective_apply, coord,
          Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, Int.cast_zero]
        rfl
    | zero => exact Exists.intro 0 ((map_zero F).trans Int.cast_zero.symm)
    | add x y _ _ hx hy =>
      refine Exists.elim hx (fun b hb => Exists.elim hy (fun c hc => ?_))
      exact Exists.intro (b+c) (by rw [map_add, hb, hc, Int.cast_add])
    | smul z y _ h =>
      refine Exists.elim h (fun b hb => Exists.intro (z*b) ?_)
      rw [<- Int.cast_smul_eq_zsmul Rat, map_smul, smul_eq_mul, hb, Int.cast_mul]
  exact Exists.intro _ (Exists.intro A (And.intro int head))

/-- The same relative class reads one on a lift after any deeper
deletion. At the last step, even the original lift can be fixed first. -/
def survives (v : hodgeClasses Rat X p) (A : Closeds X.left) (z : X.left)
    (c : RelativeCohomology Rat (stratumPair X A z) (2*p)) (x : PeriodDomain X p) : Prop :=
  stratumReading X p v.val A z c /\
    forall D, codimAtLeast X (r+1) D ->
      (Exists fun u : PatchCycles X p (Max.max A D) =>
        patchPush X p (Max.max A D) u = x /\
        relativeCohomologyEquivDualHomology Rat (stratumPair X A z) (2*p) c
          ((relativeHomologyProjection Rat (stratumPair X A z) (2*p)).hom
            (refinePush X p le_sup_left u)) = 1) /\
      (r+1 = p -> forall w : PatchCycles X p A,
        representedIn (2*p) (outside X (Max.max A D)) (outside X A) w)

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
theorem stable_reading (v : hodgeClasses Rat X p) {A : Closeds X.left} {z : X.left}
    (stable : stableBelow X p r A) (clean : cleanComponent X p r v.val A z)
    (x : PeriodDomain X p) (mem : Membership.mem (outsideImage X p A) x)
    (one : rationalPeriod X p v.val x = 1) :
    Exists fun c => survives X p r v A z c x := by
  refine Exists.elim (read_stratum X p r v.val clean) fun c hc =>
    Exists.intro c (And.intro hc ?_)
  intro D hd
  refine And.intro ?_ (fun last => penultimate_lift X p r stable last D hd)
  refine Exists.elim (LinearMap.mem_range.mp (stable D hd mem)) fun u hu =>
    Exists.intro u (And.intro hu ?_)
  have eq : patchPush X p (Max.max A D) u = x := hu
  rw [hc (refinePush X p le_sup_left u), patchPush_refine, eq, one]

/-- Price the normalized observer from the chosen stratum at all depths. -/
def stratumPrices (v : hodgeClasses Rat X p) (x : PeriodDomain X p) : Prop :=
  liftsEverywhere X p x /\ coherentObserver X p x /\ Not (patchSaving X p x) /\
  Exists fun n : Nat =>
  Exists fun B : Module.Basis (Sum Unit (Fin n)) Rat (PeriodDomain X p) =>
    integralPeriods X p B v.val /\ B (Sum.inl ()) = x /\
      forall t : Nat, 0 < t -> exactPeriodTest X p B v x t /\ boundaryPeriods X p B v x t

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem price_stratum (hp : 0 < p) (v : hodgeClasses Rat X p)
    (x : PeriodDomain X p) (lift : liftsEverywhere X p x)
    (one : rationalPeriod X p v.val x = 1) : stratumPrices X p v x := by
  have bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val) := by
    intro alg
    exact one_ne_zero (one.symm.trans ((algebraic_iff_lift_tests X p v.val).mp alg x lift))
  refine And.intro lift (And.intro (coherent_of_lifts X p x lift)
    (And.intro (fun save => (patchSaving_iff X p x).mp save lift) ?_))
  refine Exists.elim (stratum_basis X p v x one) fun n hn => Exists.elim hn fun B hb =>
    Exists.intro n (Exists.intro B (And.intro hb.1 (And.intro hb.2 ?_)))
  have mem : Membership.mem (periodLattice X p B) x :=
    Submodule.subset_span (Exists.intro _ hb.2)
  have test := exactPeriodTest_of_odd X p B v x mem lift 1
    (one.trans Int.cast_one.symm) (by decide)
  have nz := nonzero_of_exact X p B v x (test 1)
  have read := fullRankReadings_of_failure X p hp v bad
  intro t ht
  have plane := planePeriods_of_test X p B v x t ht (test t)
  have op := operators_of_periods X p B v x t (test t) plane
  exact And.intro (test t) (boundary_of_exchange X p B v x t ht nz read
    (exchange_of_operators X p B v x t op))

/-- A failed class gives one component and one relative class pairing
to one through every deeper exclusion, on the very same matrix tests. -/
theorem stalled_stratum (hp : 0 < p) (v : hodgeClasses Rat X p)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val)) :
    Exists fun k => k < p /\
    Exists fun A => Not (deeperDrop X p k A) /\
    Exists fun z => cleanComponent X p k v.val A z /\
    Exists fun x => Membership.mem (outsideImage X p A) x /\
      rationalPeriod X p v.val x = 1 /\ stratumPrices X p v x /\
        Exists fun c => survives X p k v A z c x := by
  refine Exists.elim (first_missing_depth X p v.val bad) fun k hk => ?_
  refine Exists.elim (clean_obstruction X p k v.val hk.2.1 hk.2.2) fun A ha =>
    Exists.elim ha.2 fun z hz => Exists.elim hz.2 fun x hx => ?_
  have lift := lifts_of_stableBelow X p k hk.1 ha.1 x hx.1
  refine Exists.intro k (And.intro hk.1 (Exists.intro A (And.intro
    (fun drop => (drop_iff_unstable X p k A).mp drop ha.1) ?_)))
  exact Exists.intro z (And.intro hz.1 (Exists.intro x (And.intro hx.1
    (And.intro hx.2 (And.intro (price_stratum X p hp v x lift hx.2)
      (stable_reading X p k v ha.1 hz.1 x hx.1 hx.2))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
/-- It suffices to lose any dimension of the ambient homology image,
with no requirement that a particular vector be removed. The only Hodge
inputs are the two filtered de Rham representatives of the same class. -/
theorem hodge_iff_deeper_drop :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (v : AmbientClass Y (2*q)) (s t : FilteredSource Y q),
        filteredToDeRhamCohomology Y q (2*q : Nat) s =
          fieldToDeRhamCohomologyLinear Rat Y (2*q) v ->
        filteredToDeRhamCohomology Y q (2*q : Nat) t =
          deRhamConj Y (2*q : Nat) (fieldToDeRhamCohomologyLinear Rat Y (2*q) v) ->
        forall k, k < q -> forall A z, cleanComponent Y q k v A z ->
        forall c, stratumReading Y q v A z c -> forall u : PatchCycles Y q A,
          relativeCohomologyEquivDualHomology Rat (stratumPair Y A z) (2*q) c
            ((relativeHomologyProjection Rat (stratumPair Y A z) (2*q)).hom u) = 1 ->
          deeperDrop Y q k A := by
  constructor
  next =>
    intro h Y _ _ _ q v s t hs ht k lt A z _ c read u one
    have alg : Membership.mem (algebraicCycleClassSpan Y q) v :=
      h Y q (And.intro (Exists.intro s hs) (Exists.intro t ht))
    apply (drop_iff_unstable Y q k A).mpr
    intro stable
    have lift := lifts_of_stableBelow Y q k lt stable (patchPush Y q A u)
      (Exists.intro u rfl)
    exact one_ne_zero (one.symm.trans ((read u).trans
      ((algebraic_iff_lift_tests Y q v).mp alg _ lift)))
  next =>
    intro force
    apply hodge_iff_repair.mpr
    intro Y _ _ _ q hq v n B _ y _ odd
    apply (patchSaving_iff Y q y).mpr
    intro lift
    have bad : Not (Membership.mem (algebraicCycleClassSpan Y q) v.val) := by
      intro alg
      apply odd
      exact Exists.intro 0 (by rw [(algebraic_iff_lift_tests Y q v.val).mp alg y lift]; simp)
    refine Exists.elim (stalled_stratum Y q hq v bad) fun k hk => Exists.elim hk.2 fun A ha =>
      Exists.elim ha.2 fun z hz => Exists.elim hz.2 fun x hx => ?_
    refine Exists.elim hx.2.2.2 fun c hc => ?_
    refine Exists.elim (LinearMap.mem_range.mp hx.1) fun u hu => ?_
    refine Exists.elim (divided_filtered_pair Y q v 1 (by decide)) fun w hw =>
      Exists.elim hw fun s hs => Exists.elim hs fun t ht => ?_
    have pair := ht.2.2
    apply ha.1
    refine force Y q v.val _ _ pair.1 pair.2 k hk.1 A z hz.1 c hc.1 u ?_
    exact (hc.1 u).trans ((congrArg (rationalPeriod Y q v.val) hu).trans hx.2.1)

end
end LegendreTensor.Hodge
