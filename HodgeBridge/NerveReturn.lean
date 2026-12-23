/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import NerveWeights

/-!
# One Euclidean realization for all faces of the chart nerve
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom]
    (x : ComplexPoint X) (J H : PatchOpen X)
    (r : Real) (m : Nat) (F : Finset (gridLabel X))

def nervePoint (v : F -> Real) : chartSpace X :=
  Finset.univ.sum (fun i => HSMul.hSMul (v i) (gridCenter X m i.val))

set_option maxHeartbeats 1600000 in
/-- Compare against every common point of the active balls. In
particular this applies to the original point during encoding. -/
theorem nerve_error (v : chartNerve X x H r m F) (z : chartSpace X)
    (close : activeNear X r m F v.val z) :
    Norm.norm (nervePoint X m F v.val - z) <= r / 2 := by
  let f (i : F) := HSMul.hSMul (v.val i) (gridCenter X m i.val - z)
  have unit := v.property.2.1
  have eq : Finset.univ.sum f = nervePoint X m F v.val - z := by
    unfold f nervePoint
    simp only [smul_sub, Finset.sum_sub_distrib, <- Finset.sum_smul, unit, one_smul]
  rw [<- eq]
  refine (norm_sum_le Finset.univ f).trans ?_
  calc
    _ <= Finset.univ.sum (fun i => v.val i * (r / 2)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have nn := v.property.1 i
      unfold f
      rw [norm_smul, Real.norm_of_nonneg nn]
      rcases nn.eq_or_lt with zero | pos
      next => rw [<- zero, zero_mul, zero_mul]
      next =>
        have le := (close i pos).le
        rw [dist_comm, dist_eq_norm] at le
        exact mul_le_mul_of_nonneg_left le nn
    _ = r / 2 := by rw [<- Finset.sum_mul, unit, one_mul]

abbrev nerveSpace := TopCat.of (chartNerve X x H r m F)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4800 in
/-- Decode the entire nerve inside the original chart window. -/
theorem realize_nerve (s : Finset (chartSpace X)) (fit : buffered X x J H s r) :
    Exists fun b : Quiver.Hom (nerveSpace X x H r m F) (windowSpace X s r) =>
      forall v, (b v).val = nervePoint X m F v.val := by
  let N := chartNerve X x H r m F
  let f (v : N) := nervePoint X m F v.val
  have good (v : N) : Membership.mem (chartWindow X s r) (f v) := by
    refine Exists.elim v.property.2.2 fun y hy =>
      fit.2.2 _ hy.1 (Metric.mem_closedBall.mpr ?_)
    rw [dist_eq_norm]
    exact (nerve_error X x H r m F v _ hy.2).trans (half_le_self fit.1.le)
  have cont : Continuous f := by
    unfold f nervePoint
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
  exact Exists.intro (TopCat.ofHom (ContinuousMap.mk (fun v => Subtype.mk (f v) (good v))
    (cont.subtype_mk good))) (fun _ => rfl)

end
end LegendreTensor.Hodge
