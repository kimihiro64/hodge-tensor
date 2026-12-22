/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import OpenPush

/-!
# Joint cost of detection on open domains
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

/-- Test every actual lift on every available open. A class that has no
lift on a particular open passes that test vacuously. -/
def unobserved (x : PeriodDomain X p) : Prop :=
  Membership.mem (pushKernel X p) x /\
  forall (A : Closeds X.left) (Y : CycleBase) [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] (f : Quiver.Hom (mapDomain X A) Y),
    p = dim Y.left -> forall u, patchPush X p A u = x -> openPush X p A f u = 0

theorem open_saving (pos : 0 < p) (x : PeriodDomain X p)
    (hit : Not (unobserved X p x)) : scalarRepair X p x /\ patchSaving X p x := by
  by_contra no
  apply hit
  constructor
  next =>
    by_contra h
    exact no (save_outside_kernel X p pos x h)
  next =>
    intro A Y _ _ _ f top u eq
    by_contra nz
    refine Exists.elim (open_push_repair X p A f pos top u nz) fun t ht => ?_
    rw [<- eq] at no
    exact no ht.2.2

/-- The tests above have varying domains. Use a span for the rank
estimate, without assuming their common zero set is a submodule. -/
def openResidual : Submodule Rat (PeriodDomain X p) :=
  Submodule.span Rat {x | unobserved X p x}

theorem residual_le : openResidual X p <= pushKernel X p :=
  Submodule.span_le.mpr (fun _ h => h.1)

def residualPeriods :=
  (openResidual X p).subtype.dualMap.comp
    ((rationalPeriod X p).comp (hodgeClasses Rat X p).subtype)

theorem restricted_kernel :
    LinearMap.ker (restrictedPeriods X p) <= LinearMap.ker (residualPeriods X p) := by
  intro v hv
  change restrictedPeriods X p v = 0 at hv
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun hv (Subtype.mk x.val (residual_le X p x.property))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
private theorem residual_frame (pos : 0 < p) {r : Nat} (frame : deligneFrame X p r) :
    r <= Module.finrank Rat (LinearMap.range (residualPeriods X p)) := by
  have dim := ambient_finite X p
  refine Exists.elim frame fun d hd => Exists.elim hd fun x hx => ?_
  have mem (i : Fin r) : Membership.mem (openResidual X p) (x i) := by
    apply Submodule.subset_span
    change unobserved X p (x i)
    by_contra bad
    exact (hx.2 i).2.2.1 (open_saving X p pos _ bad).2
  let w : Fin r -> LinearMap.range (residualPeriods X p) :=
    fun i => (residualPeriods X p).rangeRestrict (Subtype.mk _ (betti_hodge X p (d i)))
  have ind : LinearIndependent Rat w := by
    apply Fintype.linearIndependent_iff.mpr
    intro a h j
    let Q := (Module.Dual.eval Rat (openResidual X p) (Subtype.mk _ (mem j))).comp
      (LinearMap.range (residualPeriods X p)).subtype
    have delta (i) : Q (w i) = if i = j then 1 else 0 := hx.1 i j
    have zero := congrArg Q h
    simpa only [map_sum, map_smul, map_zero, delta, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using zero
  exact (Fintype.card_fin r).ge.trans ind.fintype_card_le_finrank

private theorem compare_ranks {a b c d h : Nat} (a1 : a + b = h)
    (c1 : c + d = h) (le : b <= d) : c <= a /\ (b < d -> c + 1 <= a) := by omega

theorem open_gap (pos : 0 < p) (g : FiltrationForm X p) (good : detectsFiltration X p g) :
    (jointRank X p g : Int) - scalarRank X p g <=
        (Module.finrank Rat (LinearMap.range (residualPeriods X p)) : Int) /\
      Module.finrank Rat (LinearMap.range (residualPeriods X p)) <=
        Module.finrank Rat (LinearMap.range (restrictedPeriods X p)) := by
  have dim := ambient_finite X p
  rw [missing_rank_eq X p g good]
  refine And.intro (Int.ofNat_le.mpr (residual_frame X p pos (maximal_deligne_frame X p pos))) ?_
  exact (compare_ranks (LinearMap.finrank_range_add_finrank_ker (restrictedPeriods X p))
    (LinearMap.finrank_range_add_finrank_ker (residualPeriods X p))
    (Submodule.finrank_mono (restricted_kernel X p))).1

/-- A period that vanishes on the undetected observers is algebraic. -/
theorem residual_zero_algebraic (pos : 0 < p) (v : AmbientClass X (2*p))
    (zero : forall y, unobserved X p y -> rationalPeriod X p v y = 0) :
    Membership.mem (algebraicCycleClassSpan X p) v := by
  apply (algebraic_iff_lift_tests X p v).mpr
  intro y lift
  apply zero
  by_contra yes
  exact (patchSaving_iff X p y).mp (open_saving X p pos y yes).2 lift

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1200000 in
private theorem strict_cut (v : hodgeClasses Rat X p)
    (zero : forall y, unobserved X p y -> rationalPeriod X p v.val y = 0)
    (x : PeriodDomain X p) (hx : Membership.mem (pushKernel X p) x)
    (one : rationalPeriod X p v.val x = 1) :
    Module.finrank Rat (LinearMap.range (residualPeriods X p)) + 1 <=
      Module.finrank Rat (LinearMap.range (restrictedPeriods X p)) := by
  have dim := ambient_finite X p
  have le : openResidual X p <= LinearMap.ker (rationalPeriod X p v.val) :=
    Submodule.span_le.mpr (fun z h => zero z h)
  have mem : Membership.mem (LinearMap.ker (residualPeriods X p)) v := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    change rationalPeriod X p v.val z.val = 0
    exact LinearMap.mem_ker.mp (le z.property)
  have strict : LinearMap.ker (restrictedPeriods X p) < LinearMap.ker (residualPeriods X p) := by
    apply lt_of_le_not_ge (restricted_kernel X p)
    intro back
    have e := LinearMap.mem_ker.mp (back mem)
    exact one_ne_zero (one.symm.trans (DFunLike.congr_fun e (Subtype.mk x hx)))
  have drop := Submodule.finrank_lt_finrank_of_lt strict
  exact (compare_ranks (LinearMap.finrank_range_add_finrank_ker (restrictedPeriods X p))
    (LinearMap.finrank_range_add_finrank_ker (residualPeriods X p))
    drop.le).2 drop

/-- A base of codimension greater than p admits all ambient observers. -/
theorem deep_domain (A : Closeds X.left) (deep : codimAtLeast X (p+1) A) :
    pushKernel X p <= outsideImage X p A :=
  fun x _ => (outside_homology_range X A (p+1) deep).1 (2*p) (by omega) x

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
/-- The original overlap supplies the zero periods on U. If every
old observer lifts on the map domain and its zero pushes can move
into U, one previously visible Hodge direction is removed from the
rank bound. No period on a fiber or algebraic representative is input. -/
theorem transition_cut (pos : 0 < p) (A : Closeds X.left)
    {Y : CycleBase} [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : Quiver.Hom (mapDomain X A) Y) (top : p = dim Y.left)
    (reach : pushKernel X p <= outsideImage X p A)
    (U V : Opens (TopCat.of (ComplexPoint X)))
    (move : forall u, Membership.mem (pushKernel X p) (patchPush X p A u) ->
      openPush X p A f u = 0 -> representedIn (2*p) U Top.top (patchPush X p A u))
    (e : Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int)))
    (x : PeriodDomain X p) (hx : Membership.mem (pushKernel X p) x)
    (one : rationalPeriod X p (reducedBetti X p pos e) x = 1)
    (b : Module.Dual Rat (OpenGroup (2*p-1) (Min.min V U)))
    (read : overlapReading p pos U V (onUnion X p U V (reducedBetti X p pos e)) b) :
    openRepair X p A f x /\
    Membership.mem (algebraicCycleClassSpan X p) (reducedBetti X p pos e) /\
    Module.finrank Rat (LinearMap.range (residualPeriods X p)) + 1 <=
      Module.finrank Rat (LinearMap.range (restrictedPeriods X p)) := by
  let v := reducedBetti X p pos e
  have force (z) (hz : Membership.mem (pushKernel X p) z) (u : PatchCycles X p A)
      (eq : patchPush X p A u = z) (zero : openPush X p A f u = 0) :
      rationalPeriod X p v z = 0 := by
    subst z
    exact from_first_zero X p U V pos v b read _ (move u hz zero)
  have kill (z) (hz : unobserved X p z) : rationalPeriod X p v z = 0 := by
    refine Exists.elim (reach hz.1) fun u hu => ?_
    exact force z hz.1 u hu (hz.2 A Y f top u hu)
  have hv := (reduced_image X p pos v).mp (Exists.intro e rfl)
  refine And.intro ?_ (And.intro (residual_zero_algebraic X p pos v kill)
    (strict_cut X p (Subtype.mk v hv) kill x hx one))
  refine Exists.elim (reach hx) fun u hu => ?_
  have nz : Not (openPush X p A f u = 0) :=
    fun zero => one_ne_zero (one.symm.trans (force x hx u hu zero))
  exact (congrArg (openRepair X p A f) (show patchPush X p A u = x from hu)).mp
    (open_push_repair X p A f pos top u nz)

theorem hodge_iff_unobserved :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (pos : 0 < q), q < dim Y.left ->
        forall (e : Hypercohomology Y (reducedForms Y q) ((2*q : Nat) - (1 : Int)))
          (x : PeriodDomain Y q), unobserved Y q x ->
          rationalPeriod Y q (reducedBetti Y q pos e) x = 1 -> patchSaving Y q x := by
  rw [hodge_iff_push_kernel]
  constructor
  next => intro all Y _ _ _ q pos inside e x hx; exact all Y q pos inside e x hx.1
  next =>
    intro test Y _ _ _ q pos inside e x _ one
    by_cases miss : unobserved Y q x
    next => exact test Y q pos inside e x miss one
    next => exact (open_saving Y q pos x miss).2

end
end LegendreTensor.Hodge
