/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import RegularEmbedding

/-!
# A positive perturbation radius for all homology readings
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom]
    (x : ComplexPoint X) (J H : PatchOpen X)
    (s : Finset (chartSpace X)) (r : Real) (fit : buffered X x J H s r)
    (q : ContinuousMap H (chartSpace X)) (eq : forall y : H, q y = fullChart X x y.val)
    (mem : forall y, Membership.mem (chartWindow X s r) (q y))

include fit eq in
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4900 in
/-- Any continuous perturbation in the common closed error ball
has exactly the same pushforward as the regular coordinate tuple. -/
theorem stable_chart (n : Nat) (a : ContinuousMap H (chartSpace X))
    (small : forall y, Norm.norm (a y - q y) <= r) :
    Exists fun safe : forall y, Membership.mem (chartWindow X s r) (a y) =>
      homologyMap Rat n (chartMap X H s r a safe) =
        homologyMap Rat n (chartMap X H s r q mem) := by
  have tube (y : H) (z : chartSpace X) (close : Norm.norm (z - q y) <= r) :
      Membership.mem (chartWindow X s r) z := by
    apply fit.2.2 y.val (subset_closure y.property)
    rw [Metric.mem_closedBall, <- eq y, dist_eq_norm]
    exact close
  let safe := fun y => tube y (a y) (small y)
  refine Exists.intro safe ?_
  let A := patchSpace X H
  let u := chartMap X H s r q mem
  let v := chartMap X H s r a safe
  let line : Prod unitInterval A -> chartSpace X := fun z =>
    q z.2 + HSMul.hSMul z.1.val (a z.2 - q z.2)
  have cont : Continuous line := by
    have cq : Continuous (fun y : Prod unitInterval A => q y.2) :=
      q.continuous.comp continuous_snd
    have ca : Continuous (fun y : Prod unitInterval A => a y.2) :=
      a.continuous.comp continuous_snd
    exact cq.add ((continuous_subtype_val.comp continuous_fst).smul (ca.sub cq))
  have good (z : Prod unitInterval A) : Membership.mem (chartWindow X s r) (line z) := by
    apply tube z.2
    unfold line
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg z.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans (small z.2)
  have hom : Nonempty (TopCat.Homotopy u v) := by
    refine Nonempty.intro (ContinuousMap.Homotopy.mk (ContinuousMap.mk
      (fun z => Subtype.mk (line z) (good z)) (cont.subtype_mk good)) ?_ ?_)
    next =>
      intro y
      apply Subtype.ext
      change q y + HSMul.hSMul (0 : Real) (a y - q y) = q y
      rw [zero_smul, add_zero]
    next =>
      intro y
      apply Subtype.ext
      change q y + HSMul.hSMul (1 : Real) (a y - q y) = a y
      rw [one_smul, add_comm, sub_add_cancel]
  exact (congrArg ModuleCat.Hom.hom
    (hom.some.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of Rat Rat) n)).symm

end
end LegendreTensor.Hodge
