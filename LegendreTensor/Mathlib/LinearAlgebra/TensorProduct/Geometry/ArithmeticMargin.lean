/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ErrorBudget
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MarginTransfer
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.OrderOptimum

/-!
# From squared errors and local restrictions to a uniform price gap

Retain the ratio of approximation price to target in multiplicative
units. Its strict comparison is meaningful even for a zero tensor.
Use one placement, the same three arrays and a common budget.
This is the price side of the modular comparison. It does not
construct a modular flat or prove the lattice obstruction.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.WeightedCut

universe u v w

open Classes

variable {c d : Fin 3 -> Real}

/-- Multiplicative form of the signed comparison on the three ratios.
Clipping is performed before the logarithm, even for a zero error. -/
def RatioGain (c u : Fin 3 -> Real) : Prop :=
  u 0 < Real.exp (-errorDebt c (Real.log (max 1 (u 1))) (Real.log (max 1 (u 2))) / c 0)

/-- At positive approximation price this is the signed log inequality. -/
theorem ratioGain_iff (hc : ValidBudget c) (u : Fin 3 -> Real) (hu : 0 < u 0) :
    RatioGain c u <->
      0 < budgetGain c (Real.log (u 0)) (Real.log (max 1 (u 1))) (Real.log (max 1 (u 2))) := by
  let D := errorDebt c (Real.log (max 1 (u 1))) (Real.log (max 1 (u 2)))
  have e : -D / c 0 * c 0 = -D := div_mul_cancel_of_imp (fun h => (hc.2.ne' h).elim)
  change u 0 < Real.exp (-D / c 0) <-> 0 < -(c 0 * Real.log (u 0) + D)
  rw [<- Real.log_lt_log_iff hu (Real.exp_pos _), Real.log_exp]
  constructor
  next =>
    intro a
    linarith only [mul_lt_mul_of_pos_right a hc.2, e]
  next =>
    intro a
    apply lt_of_mul_lt_mul_right _ hc.2.le
    linarith only [a, e]

private theorem log_clip (x : Real) (hx : 0 < x) :
    Real.log (max 1 x) = max 0 (Real.log x) := by
  rcases le_total 1 x with h | h
  next => rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
  next => rw [max_eq_left h, Real.log_one, max_eq_left (Real.log_nonpos hx.le h)]

/-- Smaller ratios inherit a strict comparison, even if any of them vanish. -/
theorem RatioGain.mono (hc : ValidBudget c) {u v : Fin 3 -> Real}
    (win : RatioGain c v) (h : forall i, u i <= v i) : RatioGain c u := by
  have e (i : Fin 3) : Real.log (max 1 (u i)) <= Real.log (max 1 (v i)) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max le_rfl (h i))
  apply lt_of_le_of_lt (h 0)
  apply lt_of_lt_of_le win
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ hc.2.le
  apply neg_le_neg
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (e 1) (hc.1.1 1))
    (mul_le_mul_of_nonneg_left (e 2) (hc.1.1 2))) le_rfl

/-- A full direct-sum win transfers to every simultaneous upper comparison
and every budget below the supplied one in the normalized order. -/
theorem ratioGain_of_bills {K : Type*} [Fintype K] {J : Fin 3 -> Type*}
    [forall i, Fintype (J i)] [forall i, Nonempty (J i)]
    (L : (i : Fin 3) -> J i -> K -> Real) (a : K -> Real)
    (hc : ValidBudget c) (hd : ValidBudget d) (h : ErrorOrder c d)
    {u : Fin 3 -> Real} (le : forall i, u i <= expBill (L i) a)
    (win : 0 < errorMargin L d a) : RatioGain c u := by
  have m := errorMargin_transfer L hc hd h win
  rw [errorMargin_budget] at m
  apply RatioGain.mono hc _ le
  apply (ratioGain_iff hc _ (expBill_pos (L 0) a)).mpr
  rwa [log_clip _ (expBill_pos (L 1) a), log_clip _ (expBill_pos (L 2) a)]

/-- At unit width and positive approximation ratio this is precisely
the strict reversed comparison in bits. The first term is log target
minus log approximation. Zero error ratios have zero excess. -/
theorem ratioGain_bits_iff (hc : ValidBudget c) (u : Fin 3 -> Real) (hu : 0 < u 0) :
    RatioGain c u <->
      c 1 * (Real.log (max 1 (u 1)) / Real.log 2) +
        c 2 * (Real.log (max 1 (u 2)) / Real.log 2) + errorEntropy c / Real.log 2 <
          c 0 * (-Real.log (u 0) / Real.log 2) := by
  rw [ratioGain_iff hc u hu]
  have e (a b : Real) : a / Real.log 2 < b / Real.log 2 <-> a < b := by
    have p := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
    have eq (x : Real) : x / Real.log 2 * Real.log 2 = x :=
      div_mul_cancel_of_imp (fun h => (p.ne' h).elim)
    constructor
    next =>
      intro lt
      have h := mul_lt_mul_of_pos_right lt p
      rwa [eq, eq] at h
    next =>
      intro lt
      apply lt_of_mul_lt_mul_right _ p.le
      rwa [eq, eq]
  rw [<- mul_div_assoc, <- mul_div_assoc, <- add_div, <- add_div, <- mul_div_assoc, e]
  unfold budgetGain errorDebt
  constructor <;> intro h <;> linarith

/-- In the opposite direction a certificate on a lower norm estimate
can reject the entire placement model. This says nothing about
the possible savings from replacing a charged sum by its restriction. -/
theorem family_budget_limit {K : Type*} [Fintype K] {J : Fin 3 -> Type*}
    [forall i, Fintype (J i)] (L : (i : Fin 3) -> J i -> K -> Real)
    {e f : Real} {B Q : Nat} {h : Fin 3 -> Nat}
    (he : 0 <= e) (ef : e <= f) (hq : 0 < Q) (hh : 0 < h 0)
    (ok : (1 + 3 * f) ^ (B + Q) < (2 : Real) ^ Q)
    (norm : (2 : Real) ^ (h 1 * Q) <= (1 + 3 * e) ^ ((h 0 + h 1) * (B + Q)))
    (prec : (2 : Real) ^ (h 2 * Q) <= (1 + 3 * e) ^ (h 2 * (B + Q)) * 2 ^ (h 0 * B))
    (lim : forall a, NetworkWeights a -> errorMargin L (countBudget h) a <= 0) :
    forall a, NetworkWeights a -> errorMargin L (sourceBudget f B Q) a <= 0 := by
  have v := source_norm_mono he ef hq ok
  have hf := (source_valid_iff (he.trans ef) hq B).mpr ok
  have rev := count_source_of_powers he hq hh norm prec
  intro a ha
  apply le_of_not_gt
  intro gain
  have m := errorMargin_transfer L v.1 hf v.2 gain
  exact (lim a ha).not_gt (errorMargin_transfer L (count_valid hh) v.1 rev m)

variable {S : Type u} [LinearOrder S] [BoundedOrder S] [Fintype S]
    {X : S -> Type v} [forall i, Fintype (X i)] {P : Type*} [Nonempty P]
    (g : P -> RingHom (Classes.{u, v, 0} S Real) NNReal)

/-- The three array terms share one coordinate domain. Addition here
is entrywise and is distinct from the direct sum used to pay for a term. -/
def arrayTarget (A : Fin 3 -> Tensor Real X) : Tensor Real X :=
  fun i => A 0 i + A 1 i + A 2 i

/-- Supremum of relative values at the specified placement. -/
def arrayRatio (A : Fin 3 -> Tensor Real X) (i : Fin 3) : Real :=
  iSup fun p => (g p (ofTensor (A i)) : Real) / (g p (ofTensor (arrayTarget A)) : Real)

variable {I : Type*} [Fintype I] (R : I -> Finset S) (ne : forall i, (R i).Nonempty)
    {K : I -> Type v} [forall i, Fintype (K i)] (z : (i : I) -> K i)
    (m : I -> Nat) {J : Fin 3 -> Type*} [forall i, Fintype (J i)]
    (rows : (i : Fin 3) -> J i -> I -> Nat) {x : S -> Real}
    (hm : forall p, Monotone (g p))
    (sp : forall p j, labelPrice (g p) 1 (fun t => Membership.mem (R j) t) =
      (R j).sup' (ne j) x - (R j).inf' (ne j) x)
    (A : Fin 3 -> Tensor Real X)
    (target : ofTensor (arrayTarget A) =
      networkRow Real (fun i t => Membership.mem (R i) t) z m)
    (maps : forall i, ofTensor (A i) <= Finset.univ.sum fun j =>
      networkRow Real (fun l t => Membership.mem (R l) t) z (rows i j))

include hm sp target maps in
/-- The actual arrays need only restrict from the charged sums.
Each member of the family may value those restrictions differently. -/
theorem arrayRatio_le (hx : Monotone x) (i : Fin 3) :
    arrayRatio g A i <=
      expBill (orderLoss R ne m (rows i) (fun _ => 0) K) (gapMass x) := by
  have e := order_family_upper R ne z m (rows i) (fun _ => 0) g hm sp hx _ (maps i)
  simpa only [arrayRatio, target, costRatio, mul_zero, Finset.sum_const_zero, Real.exp_zero,
    mul_one] using e

variable [forall i, Nonempty (J i)]

include hm sp target maps in
/-- Transfer a strict win to the actual family at the actual relative
Frobenius error, using only a squared norm bound and power tests on the
counts. The precision exponents are supplied here. Their lattice
interpretation is needed separately in a modular obstruction. -/
theorem family_budget_gain (hx : NetworkWeights (gapMass x))
    {B Q : Nat} (hq : 0 < Q) {h : Fin 3 -> Nat} (hh : 0 < h 0)
    (hy : 0 < Finset.univ.sum fun i => (arrayTarget A i) ^ 2)
    {r : Real} (hl : (Finset.univ.sum fun i => (A 1 i) ^ 2) <=
      r * Finset.univ.sum fun i => (arrayTarget A i) ^ 2)
    (admissible : (1 + 3 * Real.sqrt r) ^ (B + Q) < (2 : Real) ^ Q)
    (norm : (1 + 3 * Real.sqrt r) ^ ((h 0 + h 1) * (B + Q)) <= (2 : Real) ^ (h 1 * Q))
    (prec : (1 + 3 * Real.sqrt r) ^ (h 2 * (B + Q)) * 2 ^ (h 0 * B) <=
      (2 : Real) ^ (h 2 * Q))
    (win : 0 < errorMargin (J := J) (fun i => orderLoss R ne m (rows i) (fun _ => 0) K)
      (countBudget h) (gapMass x)) :
    let c := sourceBudget (relativeNorm (arrayTarget A) (A 1)) B Q
    And (ValidBudget c) (RatioGain c (arrayRatio g A)) := by
  have er := relativeNorm_le hy hl
  have low : 0 <= relativeNorm (arrayTarget A) (A 1) := by
    rw [relativeNorm_sqRatio]
    exact Real.sqrt_nonneg _
  have actual := source_norm_mono low er hq admissible
  have upper := (source_valid_iff (Real.sqrt_nonneg r) hq B).mpr admissible
  have comp := (source_count_iff (Real.sqrt_nonneg r) hq B hh).mpr (And.intro norm prec)
  have safe := errorMargin_transfer _ upper (count_valid hh) comp win
  refine And.intro actual.1 ?_
  exact ratioGain_of_bills _ _ actual.1 upper actual.2
    (arrayRatio_le g R ne z m rows hm sp A target maps ((gapMass_iff x).mp hx).1) safe

end TensorGeometry.WeightedCut

end
