/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CarrierProducts

/-!
# Exact section rank and the inverse cost on shrinking neighborhoods
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (A : Closeds X.left) (z : X.left)

local macro "scaleDivide" : term =>
  return Lean.mkIdent (Lean.Name.str .anonymous "le_div_iff\u2080")
local macro "unitPower" : term =>
  return Lean.mkIdent (Lean.Name.str .anonymous "pow_le_one\u2080")

variable (U : Opens (TopCat.of (ComplexPoint X))) (maximal : maximalQuiet X p v A z U)
    (x : ComplexPoint X) (full : fullGerm X A z U x)
    (O : X.left.Opens) (V : Opens (TopCat.of (ComplexPoint X)))
    (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)
    (hx : Membership.mem V x) {n : Nat} (s : Fin n -> LocalSection X O)
    (table : anchorTable X O V A U x n s)

set_option maxHeartbeats 1550000 in
include maximal inside table in
private theorem power_basis (d : Nat) (pos : 0 < d) :
    rowSpan X O V (fun i => s i ^ d) (stratumRows X z V) = Top.top := by
  refine Exists.elim table.2 fun a ha => ?_
  let B := Pi.basisFun Complex (Fin n)
  have le : Submodule.span Complex (Set.range B) <=
      rowSpan X O V (fun i => s i ^ d) (stratumRows X z V) := by
    apply Submodule.span_le.mpr
    intro w hw
    refine Exists.elim hw fun i hi => ?_
    apply Submodule.subset_span
    refine Exists.intro (a i) (And.intro
      (exception_inside X p v A z U maximal _ (ha.1 i)) ?_)
    rw [<- hi, show B i = Pi.single i (1 : Complex) from Pi.basisFun_apply _ _ _]
    funext j
    change Point.evaluate O (s j ^ d) (a i).val = _
    rw [<- rimEval_value X O V inside, map_pow, rimEval_value, ha.2, Pi.single_apply]
    split
    next => exact one_pow _
    next => exact zero_pow pos.ne'
  rw [B.span_eq] at le
  exact top_unique le

set_option maxHeartbeats 1700000 in
include maximal full inside hx table in
/-- Every positive diagonal tensor power of one fixed table
requires all n coordinates on every neighborhood. -/
theorem power_price (d : Nat) (pos : 0 < d)
    (N : Opens (TopCat.of (ComplexPoint X))) (hn : Membership.mem N x) :
    rowCode X O V (fun i => s i ^ d) (localRows X A U V N) n /\
      forall m, rowCode X O V (fun i => s i ^ d) (localRows X A U V N) m -> n <= m := by
  have price := local_price X p v A z U maximal x full O V inside hx N hn (fun i => s i ^ d)
  have eq := power_basis X p v A z U maximal x O V inside s table d pos
  rw [eq, finrank_top, Module.finrank_fin_fun] at price
  exact price

/-- Measure a finite linear reconstruction on the same exceptional
points. The target is a single unit entry, with arbitrary complex weights. -/
def momentCost (N : Opens (TopCat.of (ComplexPoint X))) (B : Real) : Prop :=
  forall (d : Nat) (i : Fin n) (m : Nat) (y : Fin m -> V) (c : Fin m -> Complex),
    (forall j, Membership.mem (localRows X A U V N) (y j)) ->
    Finset.univ.sum (fun j => c j * Point.evaluate O (s i ^ d) (y j).val) = 1 ->
    B ^ d <= Finset.univ.sum (fun j => Norm.norm (c j))

set_option maxHeartbeats 1700000 in
include inside hx table in
/-- Choose the neighborhood after the desired base, before the
power or the reconstruction. No bound on the number of samples. -/
theorem inverse_price (B : Real) (pos : 0 < B) :
    Exists fun N : Opens (TopCat.of (ComplexPoint X)) => Membership.mem N x /\
      (forall y : V, Membership.mem N y.val -> forall i,
        Norm.norm (Point.evaluate O (s i) y.val) < 1 / B) /\
      momentCost X A U O V s N B := by
  let b : V := Subtype.mk x hx
  let F := sectionTuple X O V n inside s
  have zero : F b = 0 := funext table.1
  let S := Set.preimage F (Metric.ball 0 (1/B))
  have near : Membership.mem S b := by
    change Membership.mem (Metric.ball 0 (1/B)) (F b)
    rw [zero]
    exact Metric.mem_ball_self (one_div_pos.mpr pos)
  have op : IsOpen S := Metric.isOpen_ball.preimage F.continuous
  refine Exists.elim (isOpen_induced_iff.mp op) fun W hw => ?_
  let N : Opens (TopCat.of (ComplexPoint X)) := Opens.mk W hw.1
  have eq : Set.preimage (fun y : V => y.val) W = S := hw.2
  have small (y : V) (hy : Membership.mem N y.val) (i : Fin n) :
      Norm.norm (Point.evaluate O (s i) y.val) < 1 / B := by
    have mem : Membership.mem (Set.preimage (fun a : V => a.val) W) y := hy
    rw [eq] at mem
    have dist := Metric.mem_ball.mp (show Membership.mem (Metric.ball 0 (1/B)) (F y) from mem)
    rw [dist_zero_right] at dist
    exact (norm_le_pi_norm (F y) i).trans_lt dist
  have has : Membership.mem (Set.preimage (fun a : V => a.val) W) b := by
    rw [eq]
    exact near
  refine Exists.intro N (And.intro has (And.intro small ?_))
  intro d i m y c mem hit
  let u (j : Fin m) := c j * Point.evaluate O (s i ^ d) (y j).val
  have sum : Finset.univ.sum u = 1 := hit
  have le := mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ u) (pow_nonneg pos.le d)
  rw [sum, norm_one, mul_one, Finset.mul_sum] at le
  refine le.trans (Finset.sum_le_sum ?_)
  intro j _
  let h := Point.evaluate O (s i) (y j).val
  have scaled : B * Norm.norm h <= 1 := by
    rw [mul_comm]
    exact (scaleDivide pos).mp (small (y j) (mem j).2 i).le
  have bnd : (B * Norm.norm h) ^ d <= 1 := by
    exact unitPower (mul_nonneg pos.le (norm_nonneg _)) scaled
  have eqv : Point.evaluate O (s i ^ d) (y j).val = h ^ d := by
    rw [<- rimEval_value X O V inside, map_pow, rimEval_value]
  change B ^ d * Norm.norm (c j * Point.evaluate O (s i ^ d) (y j).val) <= _
  rw [eqv, norm_mul, norm_pow, mul_left_comm, <- mul_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) bnd

end
end LegendreTensor.Hodge
