/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import GermCalibration

/-!
# Centering the ambient lifts of normalized analytic transitions
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

variable (A : Closeds X.left) (z : X.left) (a : linkClass X p (Min.min V U))


/-- A single homology class works on arbitrarily small overlaps.
It must lift the actual unit link on each such overlap. -/
def fixedLift (y : V) (b : outsideImage X p A) : Prop :=
  Membership.mem (outside X A) y.val /\
  forall W : Opens (TopCat.of (ComplexPoint X)), Membership.mem W y.val ->
    W <= outside X A -> forall le : W <= V,
    Exists fun w : OpenGroup (2*p-1) (Min.min W U) =>
      openHomologyMap (2*p-1) (show Min.min W U <= W from inf_le_left) w = 0 /\
      openHomologyMap (2*p-1) (show Min.min W U <= U from inf_le_right) w = 0 /\
      let t := openHomologyMap (2*p-1) (inf_le_inf le (le_refl U)) w
      linkLift X p hp U V b.val t /\ linkDual X p (Min.min V U) a t = 1

theorem fixedLift.period (read : readsTransition X p v hp U V a)
    (y : V) (b : outsideImage X p A) (lift : fixedLift X p hp U V A a y b) :
    rationalPeriod X p v b.val = 1 := by
  let W := Min.min V (outside X A)
  refine Exists.elim (lift.2 W (And.intro y.property lift.1) inf_le_right inf_le_left)
    fun w hw => ?_
  exact (read_link X p v hp U V _ read _ _ hw.2.2.1).symm.trans hw.2.2.2

private theorem charged_outside (y : V) (hit : chargedCenter X p U V A a y) :
    Membership.mem (exceptionSet X A U) y.val := by
  refine And.intro hit.1 ?_
  intro h
  let W := Min.min (Min.min V U) (outside X A)
  have le : W <= Min.min V U := inf_le_left
  refine Exists.elim (hit.2 W (And.intro (And.intro y.property h) hit.1)
    inf_le_right (le.trans inf_le_left)) fun w hw => ?_
  have e := DFunLike.congr_fun (openHomologyMap_comp (2*p-1)
    (show Min.min W U <= W from inf_le_left) le) w
  rw [LinearMap.comp_apply, hw.1, map_zero] at e
  exact zero_ne_one (((congrArg (linkDual X p (Min.min V U) a) e).trans
    (map_zero _)).symm.trans hw.2.2)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
/-- Stabilize the ambient image before choosing the normalized lift. -/
theorem fixed_lift_exists (maximal : maximalQuiet X p v A z U)
    (read : readsTransition X p v hp U V a)
    (y : V) (hit : chargedCenter X p U V A a y) :
    Exists fun b : outsideImage X p A => fixedLift X p hp U V A a y b := by
  classical
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let I : Opens (TopCat.of (ComplexPoint X)) -> Submodule Rat (PeriodDomain X p) := fun W =>
    LinearMap.range (openHomologyMap (2*p) (show Max.max W U <= Top.top from le_top))
  have mono {W P} (le : W <= P) : I W <= I P := by
    intro b hb
    let i := sup_le_sup le (le_refl U)
    refine Exists.elim hb fun d hd => Exists.intro (openHomologyMap (2*p) i d) ?_
    exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) d).symm.trans hd
  let possible := fun r : Nat => Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
    Membership.mem W y.val /\ W <= outside X A /\ Module.finrank Rat (I W) = r
  have found : Exists possible :=
    Exists.intro _ (Exists.intro (outside X A) (And.intro hit.1 (And.intro le_rfl rfl)))
  refine Exists.elim (Nat.find_spec found) fun P hP =>
    Exists.elim (exception_charge X p v A z U maximal y.val
      (charged_outside X p U V A a y hit) P hP.1 hP.2.1) fun d hd => ?_
  let c : PeriodDomain X p := openHomologyMap (2*p) (show Max.max P U <= Top.top from le_top) d
  let r := rationalPeriod X p v c
  have nz : Not (r = 0) := hd
  let b := HSMul.hSMul (Inv.inv r) c
  have one : rationalPeriod X p v b = 1 := by
    unfold b
    rw [map_smul, smul_eq_mul]
    exact (mul_comm _ _).trans ((div_eq_mul_inv r r).symm.trans (div_self nz))
  have mem : Membership.mem (I P) b := (I P).smul_mem _ (Exists.intro d rfl)
  have sub : I P <= outsideImage X p A := by
    intro u hu
    let i := sup_le hP.2.1 maximal.2.1
    refine Exists.elim hu fun w hw => Exists.intro (openHomologyMap (2*p) i w) ?_
    exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) w).symm.trans hw
  refine Exists.intro (Subtype.mk b (sub mem)) (And.intro hit.1 ?_)
  intro W hy _ le
  have bound : Module.finrank Rat (I P) <= Module.finrank Rat (I (Min.min P W)) := by
    rw [hP.2.2]
    exact Nat.find_min' found (Exists.intro (Min.min P W)
      (And.intro (And.intro hP.1 hy) (And.intro (inf_le_left.trans hP.2.1) rfl)))
  have eq : I (Min.min P W) = I P :=
    Submodule.eq_of_le_of_finrank_le (mono inf_le_left) bound
  have keep : Membership.mem (I W) b :=
    mono (show Min.min P W <= W from inf_le_right) (eq.ge mem)
  refine Exists.elim keep fun u hu =>
    Exists.elim (excise_link X p hp U V W le u b hu) fun w hw =>
    Exists.intro w (And.intro hw.1 (And.intro hw.2.1 (And.intro hw.2.2 ?_)))
  exact (read_link X p v hp U V _ read b _ hw.2.2).trans one

abbrev liftKernel :=
  LinearMap.ker ((rationalPeriod X p v).domRestrict (outsideImage X p A))

theorem lift_width (u : PatchCycles X p A)
    (unit : rationalPeriod X p v (patchPush X p A u) = 1) :
    Module.finrank Rat (liftKernel X p v A) + 1 = Module.finrank Rat (outsideImage X p A) := by
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let P := (rationalPeriod X p v).domRestrict (outsideImage X p A)
  let b : outsideImage X p A := Subtype.mk (patchPush X p A u) (Exists.intro u rfl)
  have range : LinearMap.range P = Top.top := by
    apply LinearMap.range_eq_top.mpr
    intro q
    refine Exists.intro (HSMul.hSMul q b) ?_
    rw [map_smul, show P b = 1 from unit, smul_eq_mul, mul_one]
  have eq := LinearMap.finrank_range_add_finrank_ker P
  rw [range, finrank_top, Module.finrank_self, add_comm] at eq
  exact eq

/-- Each column is a rational-linear probe on the old outside image.
The inputs are the same lifts for every column. -/
def liftTable {n : Nat} (b : outsideImage X p A) (u : Fin n -> outsideImage X p A)
    (L : Fin n -> LinearMap (RingHom.id Rat) (outsideImage X p A) Real) :
    Matrix (Fin n) (Fin n) Real :=
  Matrix.of fun i j => L j (u i - b)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
/-- The readers can be chosen before the probes. Their matrix has
one column per kernel coordinate, even for simultaneous tests. -/
theorem centered_samples (read : readsTransition X p v hp U V a)
    (s : Fin (Module.finrank Rat (liftKernel X p v A)) -> lowSample X p V)
    (tables : readsTables X p V s)
    {n : Nat} (y : V) (t : Fin n -> V)
    (b : outsideImage X p A) (u : Fin n -> outsideImage X p A)
    (ref : fixedLift X p hp U V A a y b)
    (rows : forall i, fixedLift X p hp U V A a (t i) (u i)) :
    Exists fun F : sampleReader X p V => Exists fun E : Fin n -> sampleReader X p V =>
      calibratedAt X p V y F /\ (forall i, calibratedAt X p V (t i) (E i)) /\
      forall L, Exists fun D : Matrix (Fin (Module.finrank Rat (liftKernel X p v A)))
        (Fin n) Real => sampleDifferences X p V s F E * D = liftTable X p A b u L := by
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let K := liftKernel X p v A
  let B := Module.finBasis Rat K
  have mem (i : Fin n) : Membership.mem K (u i - b) := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub]
    exact sub_eq_zero.mpr ((fixedLift.period X p v hp U V A a read _ _ (rows i)).trans
      (fixedLift.period X p v hp U V A a read _ _ ref).symm)
  let h (i : Fin n) : K := Subtype.mk (u i - b) (mem i)
  let C : Matrix (Fin n) (Fin (Module.finrank Rat K)) Real :=
    Matrix.of fun i j => (B.repr (h i) j : Real)
  refine Exists.elim (tables n y t C) fun F hf => Exists.elim hf fun E he =>
    Exists.intro F (Exists.intro E (And.intro he.1 (And.intro he.2.1 ?_)))
  intro L
  let M (j : Fin n) := (L j).domRestrict K
  refine Exists.intro (Matrix.of fun i j => M j (B i)) ?_
  rw [he.2.2]
  apply Matrix.ext
  intro i j
  have eq := congrArg (M j) (B.sum_repr (h i))
  rw [map_sum] at eq
  simp only [map_smul, Rat.smul_def] at eq
  rw [Matrix.mul_apply]
  exact eq

end
end LegendreTensor.Hodge
