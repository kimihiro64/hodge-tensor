/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import DelignePeriods
import DetectorPeriods
import SupportTransfer

/-!
# Independent analytic lifts tested simultaneously modulo cycles
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

def missingMap :=
  (algebraicCycleClassSpan X p).mkQ.comp (hodgeClasses Rat X p).subtype

abbrev MissingSpace := LinearMap.range (missingMap X p)

abbrev missingRank := Module.finrank Rat (MissingSpace X p)

private theorem rank_sum {h a k : Nat} (e : k+a = h) :
    (h : Int) - a = k := by omega

set_option maxHeartbeats 1200000 in
theorem missing_rank_eq (f : FiltrationForm X p) (good : detectsFiltration X p f) :
    (jointRank X p f : Int) - scalarRank X p f = missingRank X p := by
  have dim := ambient_finite X p
  have e := LinearMap.finrank_range_add_finrank_ker (missingMap X p)
  have ker : Module.finrank Rat (LinearMap.ker (missingMap X p)) =
      Module.finrank Rat (capturedHodge X p) := by
    rw [<- Submodule.finrank_map_subtype_eq (hodgeClasses Rat X p), missingMap,
      LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.map_comap_subtype]
    rfl
  have sum := (congrArg (Nat.add (missingRank X p)) ker.symm).trans e
  exact (detector_gap X p f good).trans (rank_sum sum)

omit [IsProjective X.hom] in
theorem betti_hodge (d : DeligneClass X p) :
    Membership.mem (hodgeClasses Rat X p) (deligneBetti X p d) :=
  (deligne_image X p _).mp (Exists.intro d rfl)

/-- One identity matrix of rational periods. Each diagonal entry
has to satisfy the arithmetic comparisons at all positive depths. -/
def deligneFrame (r : Nat) : Prop :=
  Exists fun d : Fin r -> DeligneClass X p =>
  Exists fun x : Fin r -> PeriodDomain X p =>
    (forall i j, rationalPeriod X p (deligneBetti X p (d i)) (x j) =
      if i = j then 1 else 0) /\
    forall i, stratumPrices X p (Subtype.mk _ (betti_hodge X p (d i))) (x i)

set_option maxRecDepth 2600 in
set_option maxHeartbeats 550000 in
private theorem missing_coordinates :
    Exists fun u : Fin (missingRank X p) -> hodgeClasses Rat X p =>
    Exists fun L : Fin (missingRank X p) -> Module.Dual Rat (AmbientClass X (2*p)) =>
      (forall i j, L j (u i).val = if i = j then 1 else 0) /\
      forall j, forall c : algebraicCycleClassSpan X p, L j c.val = 0 := by
  have dim := ambient_finite X p
  let W := MissingSpace X p
  let B := Module.finBasis Rat W
  have inj : Function.Injective W.subtype := Subtype.val_injective
  refine Exists.elim (W.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj))
    fun R hR => ?_
  have pre (i : Fin (missingRank X p)) :
      Exists fun u => missingMap X p u = (B i).val := (B i).property
  choose u hu using pre
  let A := algebraicCycleClassSpan X p
  let L := fun j => ((B.coord j).comp R).comp A.mkQ
  refine Exists.intro u (Exists.intro L (And.intro ?_ ?_))
  next =>
    intro i j
    change B.coord j (R (missingMap X p (u i))) = _
    have re : R (B i).val = B i := DFunLike.congr_fun hR (B i)
    have eq := (congrArg R (hu i)).trans re
    exact (congrArg (B.coord j) eq).trans
      ((DFunLike.congr_fun (B.repr_self i) j).trans Finsupp.single_apply)
  next =>
    intro i c
    change B.coord i (R (A.mkQ c.val)) = 0
    have z : A.mkQ c.val = 0 := (Submodule.Quotient.mk_eq_zero A).mpr c.property
    exact (congrArg (B.coord i) ((congrArg R z).trans (map_zero R))).trans
      (map_zero (B.coord i))

set_option maxRecDepth 3600 in
set_option maxHeartbeats 600000 in
theorem maximal_deligne_frame (hp : 0 < p) : deligneFrame X p (missingRank X p) := by
  refine Exists.elim (missing_coordinates X p) fun u hu => Exists.elim hu fun L hL => ?_
  choose d hd using fun i => (deligne_image X p (u i).val).mpr (u i).property
  choose x hx using fun j => realize_period_test X p (L j)
  have delta (i j : Fin (missingRank X p)) :
      rationalPeriod X p (deligneBetti X p (d i)) (x j) = if i = j then 1 else 0 := by
    rw [hd, hx, hL.1]
  refine Exists.intro d (Exists.intro x (And.intro delta ?_))
  intro i
  refine price_stratum X p hp _ (x i) ?_ ((delta i i).trans (ite_eq_left rfl))
  intro z h
  apply (componentPeriod_zero_iff X p z h (x i)).mp
  apply cycle_period_zero X p (x i) _ z h
  intro c
  exact (hx i c.val).trans (hL.2 i c)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 750000 in
theorem deligne_frame_bound {r : Nat} (frame : deligneFrame X p r) :
    r <= missingRank X p := by
  have dim := ambient_finite X p
  refine Exists.elim frame fun d hd => Exists.elim hd fun x hx => ?_
  let w : Fin r -> MissingSpace X p :=
    fun i => (missingMap X p).rangeRestrict (Subtype.mk _ (betti_hodge X p (d i)))
  have ind : LinearIndependent Rat w := by
    apply Fintype.linearIndependent_iff.mpr
    intro a h j
    let A := algebraicCycleClassSpan X p
    let L := (Module.Dual.eval Rat (PeriodDomain X p) (x j)).comp (rationalPeriod X p)
    have kill : A <= LinearMap.ker L := by
      intro y hy
      exact (algebraic_iff_lift_tests X p y).mp hy (x j) (hx.2 j).1
    let Q := (A.liftQ L kill).comp (MissingSpace X p).subtype
    have delta (i) : Q (w i) = if i = j then 1 else 0 := hx.1 i j
    have zero := congrArg Q h
    simpa only [map_sum, map_smul, map_zero, delta, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using zero
  exact (Fintype.card_fin r).ge.trans ind.fintype_card_le_finrank

/-- The size of a largest simultaneous test is exactly the signed rank gap. -/
theorem frame_gap (hp : 0 < p) (f : FiltrationForm X p) (good : detectsFiltration X p f) :
    Exists fun r : Nat => deligneFrame X p r /\
      (jointRank X p f : Int) - scalarRank X p f = r /\
      forall s, deligneFrame X p s -> s <= r := by
  exact Exists.intro (missingRank X p) (And.intro (maximal_deligne_frame X p hp)
    (And.intro (missing_rank_eq X p f good) (fun _ => deligne_frame_bound X p)))

private theorem frame_zero {j i s r : Nat}
    (e : (j : Int) - i = s) (le : j <= i) (b : r <= s) : r = 0 := by omega

private theorem frame_le {j i r : Nat}
    (e : (j : Int) - i = r) (z : r = 0) : j <= i := by omega

theorem hodge_iff_no_frame :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat), 0 < q -> forall r, deligneFrame Y q r -> r = 0 := by
  constructor
  next =>
    intro h Y _ _ _ q hq r hr
    refine Exists.elim (detector_exists Y q) fun f hf =>
      Exists.elim (frame_gap Y q hq f hf) fun s hs => ?_
    have le := (rank_test_iff Y q f hf).mpr (h Y q)
    exact frame_zero hs.2.1 le (hs.2.2 r hr)
  next =>
    intro test
    apply hodge_iff_joint_rank.mpr
    intro Y _ _ _ q hq
    refine Exists.elim (detector_exists Y q) fun f hf => Exists.intro f (And.intro hf ?_)
    refine Exists.elim (frame_gap Y q hq f hf) fun r hr => ?_
    have z := test Y q hq r hr.1
    exact frame_le hr.2.1 z

end
end LegendreTensor.Hodge
