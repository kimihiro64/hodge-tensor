/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TopCycles

/-!
# Saving a rank by pushing the observer to top degree
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

section Fiber

variable {Y : CycleBase} [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : Quiver.Hom X Y) [Flat f.left]

/-- A selected codimension-p point over y supports the actual target
component class on the singleton fiber of the identity. -/
private theorem point_support (t : ComplexPoint Y) (z : Y.left)
    (mem : Membership.mem (centralFiber Y (CategoryStruct.id Y) t : Set Y.left) z)
    (h : Order.coheight z = p) :
    let Z := centralFiber Y (CategoryStruct.id Y) t
    Exists fun c : SupportedClass Y (analyticSupport Y Z) (2*p) =>
      AlgebraicGeometry.ComplexPoint.forgetSupport Rat Y (analyticSupport Y Z) (2*p) c =
        cycleComponentSheafClass Y z h := by
  intro Z
  apply (supported_iff_off_periods Y p Z _).mpr
  intro x out
  have eq : z = Point.underlying (X := Y) t := mem
  have cl : (Z : Set Y.left) = closure ({z} : Set Y.left) := by
    rw [eq, (underlying_closed t).closure_eq]
    rfl
  have id : analyticSupport Y Z = cycleComponentAnalyticClosedSupport Y z := by
    apply Closeds.ext
    change Set.preimage (Point.underlying (X := Y)) (Z : Set Y.left) =
      Set.preimage (Point.underlying (X := Y)) (closure ({z} : Set Y.left))
    rw [cl]
  rw [rationalPeriod_component]
  apply (componentPeriod_zero_iff Y p z h x).mpr
  unfold outside at out
  rw [id] at out
  exact out.choose_spec

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
/-- The only detection test is on the pushforward of x. No algebraic
support on X, overlap data or chart is supplied by the caller. -/
theorem push_repair (pos : 0 < p) (top : p = dim Y.left)
    (x : PeriodDomain X p) (nz : Not (periodPush f p x = 0)) :
    Exists fun t : ComplexPoint Y => centralRepair X p f t x := by
  refine Exists.elim (top_repair Y p pos top _ nz) fun t result => Exists.intro t ?_
  refine Exists.elim result.2.2.1 fun z hz => Exists.elim hz.2 fun h hit => ?_
  let A := centralFiber Y (CategoryStruct.id Y) t
  let Z := inverseSupport f A
  let w := cycleComponentSheafClass Y z h
  have depth : codimAtLeast X p Z := inverseSupport_codim f p A result.2.1
  have c := supported_periodPull f p A w (point_support p t z hz.1 h)
  have miss : Not (representedIn (2*p) (outside X Z) Top.top x) := by
    intro out
    have zero := (supported_iff_off_periods X p Z _).mp c x out
    rw [periodPull_apply] at zero
    apply hit.1
    unfold w at zero
    rwa [rationalPeriod_component] at zero
  refine Exists.elim (detect_inside X p Z depth x miss) fun a ha =>
    Exists.elim ha.2 fun q hq => ?_
  have pay := price_component X p x a q hq
  refine And.intro top.symm (And.intro depth (And.intro ?_
    (And.intro pay.2 (scalarRepair.saving X p x pay.2))))
  exact Exists.intro a (And.intro ha.1 (Exists.intro q (And.intro hq pay.1)))

end Fiber

/-- Simultaneous kernel over all smooth projective p-dimensional
targets and flat maps from this variety. -/
def pushKernel : Submodule Rat (PeriodDomain X p) where
  carrier := {x | forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] (f : Quiver.Hom X Y) [Flat f.left],
    p = dim Y.left -> periodPush f p x = 0}
  zero_mem' := by
    intro Y _ _ _ f _ _
    exact map_zero _
  add_mem' := by
    intro x y hx hy Y _ _ _ f _ top
    rw [map_add, hx Y f top, hy Y f top, add_zero]
  smul_mem' := by
    intro a x hx Y _ _ _ f _ top
    rw [map_smul, hx Y f top, smul_zero]

/-- A single nonzero top push is enough, regardless of all other maps. -/
theorem save_outside_kernel (pos : 0 < p) (x : PeriodDomain X p)
    (outside : Not (Membership.mem (pushKernel X p) x)) :
    scalarRepair X p x /\ patchSaving X p x := by
  by_contra fail
  apply outside
  intro Y _ _ _ f _ top
  by_contra nz
  exact Exists.elim (push_repair X p f pos top x nz) fun _ h => fail h.2.2.2

/-- Only periods restricted to the common kernel can remain unpaid. -/
def restrictedPeriods :=
  (pushKernel X p).subtype.dualMap.comp
    ((rationalPeriod X p).comp (hodgeClasses Rat X p).subtype)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
theorem restricted_frame (pos : 0 < p) {r : Nat} (frame : deligneFrame X p r) :
    r <= Module.finrank Rat (LinearMap.range (restrictedPeriods X p)) := by
  have dim := ambient_finite X p
  refine Exists.elim frame fun d hd => Exists.elim hd fun x hx => ?_
  have mem (i : Fin r) : Membership.mem (pushKernel X p) (x i) := by
    by_contra bad
    exact (hx.2 i).2.2.1 (save_outside_kernel X p pos _ bad).2
  let w : Fin r -> LinearMap.range (restrictedPeriods X p) :=
    fun i => (restrictedPeriods X p).rangeRestrict (Subtype.mk _ (betti_hodge X p (d i)))
  have ind : LinearIndependent Rat w := by
    apply Fintype.linearIndependent_iff.mpr
    intro a h j
    let Q := (Module.Dual.eval Rat (pushKernel X p) (Subtype.mk _ (mem j))).comp
      (LinearMap.range (restrictedPeriods X p)).subtype
    have delta (i) : Q (w i) = if i = j then 1 else 0 := hx.1 i j
    have zero := congrArg Q h
    simpa only [map_sum, map_smul, map_zero, delta, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using zero
  exact (Fintype.card_fin r).ge.trans ind.fintype_card_le_finrank

/-- The signed gap is bounded by a single restriction rank. Rank-nullity
charges the intersection of the kernels once, even for redundant maps. -/
theorem push_gap (pos : 0 < p) (g : FiltrationForm X p) (good : detectsFiltration X p g) :
    (jointRank X p g : Int) - scalarRank X p g <=
      (Module.finrank Rat (LinearMap.range (restrictedPeriods X p)) : Int) /\
    Module.finrank Rat (LinearMap.range (restrictedPeriods X p)) +
      Module.finrank Rat (LinearMap.ker (restrictedPeriods X p)) =
        Module.finrank Rat (hodgeClasses Rat X p) := by
  have dim := ambient_finite X p
  rw [missing_rank_eq X p g good]
  exact And.intro (Int.ofNat_le.mpr (restricted_frame X p pos (maximal_deligne_frame X p pos)))
    (LinearMap.finrank_range_add_finrank_ker (restrictedPeriods X p))

/-- The unrestricted reverse direction uses the explicit fiber
construction for every observer outside the common kernel. -/
theorem hodge_iff_push_kernel :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (pos : 0 < q), q < dim Y.left ->
        forall (e : Hypercohomology Y (reducedForms Y q) ((2*q : Nat) - (1 : Int)))
          (x : PeriodDomain Y q), Membership.mem (pushKernel Y q) x ->
          rationalPeriod Y q (reducedBetti Y q pos e) x = 1 -> patchSaving Y q x := by
  rw [hodge_iff_interior]
  constructor
  next => intro all Y _ _ _ q pos inside e x _; exact all Y q pos inside e x
  next =>
    intro test Y _ _ _ q pos inside e x one
    by_cases mem : Membership.mem (pushKernel Y q) x
    next => exact test Y q pos inside e x mem one
    next => exact (save_outside_kernel Y q pos x mem).2

end
end LegendreTensor.Hodge
