/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.NetworkSimplex
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact finite optimization of the logarithmic price of a sum

Columns are choices of placement and rows are summands, counted
with multiplicity. Entries are losses, so the objective is the negative
logarithm of the total exponential cost. Every distribution on rows
gives an upper certificate, including distributions with zero entries.
A minimizer of the total cost gives a matching certificate.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.WeightedCut

universe u v w

open Classes

variable {J K : Type*} [Fintype J] [Fintype K] (L : J -> K -> Real)
    {a : K -> Real} {p : J -> Real}

/-- Loss of one row at the chosen column frequencies. -/
def rowMix (a : K -> Real) (j : J) : Real :=
  Finset.univ.sum fun k => a k * L j k

/-- The cost before taking the logarithm. -/
def expBill (a : K -> Real) : Real :=
  Finset.univ.sum fun j => Real.exp (rowMix L a j)

/-- The margin, in natural logarithms. -/
def margin (a : K -> Real) : Real := -Real.log (expBill L a)

/-- Negative mean loss minus entropy in one column. -/
def penalty (p : J -> Real) (k : K) : Real :=
  Finset.univ.sum fun j => p j * (Real.log (p j) - L j k)

/-- The largest column penalty, an upper certificate for all mixtures. -/
def dualPrice [Nonempty K] (p : J -> Real) : Real :=
  Finset.univ.sup' Finset.univ_nonempty (penalty L p)

/-- Probability proportional to each row's contribution to the cost. -/
def rowShare (a : K -> Real) (j : J) : Real :=
  Real.exp (rowMix L a j) / expBill L a

/-- The cost is positive even if some column weights are zero. -/
theorem expBill_pos [Nonempty J] (a : K -> Real) : 0 < expBill L a :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- All cost shares are positive and add to one. -/
theorem rowShare_weights [Nonempty J] (a : K -> Real) : NetworkWeights (rowShare L a) := by
  refine And.intro (fun _ => (div_pos (Real.exp_pos _) (expBill_pos L a)).le) ?_
  unfold rowShare
  rw [<- Finset.sum_div]
  exact div_self (expBill_pos L a).ne'

/-- Subtracting the loss from a log share leaves the common margin. -/
theorem log_share [Nonempty J] (a : K -> Real) (j : J) :
    Real.log (rowShare L a j) = rowMix L a j + margin L a := by
  rw [rowShare, Real.log_div (Real.exp_pos _).ne' (expBill_pos L a).ne', Real.log_exp]
  rfl

private theorem log_tangent {x y : Real} (hx : 0 <= x) (hy : 0 < y) :
    x * (Real.log y - Real.log x) <= y - x := by
  rcases eq_or_lt_of_le hx with h | h
  next => rw [<- h, zero_mul, sub_zero]; exact hy.le
  next =>
    rw [<- Real.log_div hy.ne' h.ne']
    have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy h)) hx
    rwa [mul_sub, mul_comm x (y / x),
      div_mul_cancel_of_imp (fun he => (h.ne' he).elim), mul_one] at b

/-- Average the column penalties using the same weights as the row losses. -/
theorem penalty_average (p : J -> Real) (ha : NetworkWeights a) :
    (Finset.univ.sum fun k => a k * penalty L p k) =
      Finset.univ.sum fun j => p j * (Real.log (p j) - rowMix L a j) := by
  simp only [penalty, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_left_comm (a _) (p j), <- Finset.mul_sum]
  simp only [mul_sub (a _), Finset.sum_sub_distrib, <- Finset.sum_mul, ha.2, one_mul, rowMix]

/-- Every row distribution bounds every placement, including boundary points. -/
theorem weak_duality [Nonempty J] [Nonempty K] (ha : NetworkWeights a) (hp : NetworkWeights p) :
    margin L a <= dualPrice L p := by
  have r (j : J) : p j * margin L a <=
      p j * (Real.log (p j) - rowMix L a j) + (rowShare L a j - p j) := by
    have t := log_tangent (hp.1 j)
      (show 0 < rowShare L a j from div_pos (Real.exp_pos _) (expBill_pos L a))
    rw [log_share] at t
    calc
      _ = p j * (Real.log (p j) - rowMix L a j) +
          p j * (rowMix L a j + margin L a - Real.log (p j)) := by ring
      _ <= _ := add_le_add_right t _
  have b := Finset.sum_le_sum (s := Finset.univ) (fun j _ => r j)
  rw [<- Finset.sum_mul, hp.2, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    (rowShare_weights L a).2, hp.2, sub_self, add_zero, <- penalty_average L p ha] at b
  have h (k : K) : penalty L p k <= dualPrice L p :=
    Finset.le_sup' (penalty L p) (Finset.mem_univ k)
  have e := Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => mul_le_mul_of_nonneg_left (h k) (ha.1 k))
  rw [<- Finset.sum_mul, ha.2, one_mul] at e
  exact b.trans e

open Classical in
private def pureColumn (k i : K) : Real := if i = k then 1 else 0

private theorem pure_weights (k : K) : NetworkWeights (pureColumn k) := by
  classical
  refine And.intro (fun i => ?_) ?_
  next => simp only [pureColumn]; split <;> simp
  next => unfold pureColumn; simp

/-- Attainment on the closed simplex, without a positivity assumption on
the minimizing coordinates. -/
theorem min_expBill [Nonempty K] :
    Exists fun a => And (NetworkWeights a)
      (forall b, NetworkWeights b -> expBill L a <= expBill L b) := by
  let s := {b : K -> Real | NetworkWeights b}
  have compact : IsCompact s := by
    have c := isCompact_pi_infinite (s := fun _ : K => Set.Icc (0 : Real) 1)
      (fun _ => isCompact_Icc)
    have d : Continuous (fun b : K -> Real => Finset.univ.sum b) :=
      continuous_finsetSum (f := fun (k : K) (b : K -> Real) => b k) _
        (fun k _ => continuous_apply k)
    have e := c.inter_right (isClosed_eq d (continuous_const (y := (1 : Real))))
    refine Eq.mpr (congrArg IsCompact ?_) e
    apply Set.ext
    intro b
    constructor
    next =>
      intro h
      exact And.intro (fun k => And.intro (h.1 k)
        ((Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ k)).trans h.2.le)) h.2
    next =>
      intro h
      exact And.intro (fun k => (h.1 k).1) h.2
  have ne : s.Nonempty :=
    Exists.intro _ (pure_weights (Classical.arbitrary K))
  have cont : Continuous (expBill L) := by
    apply continuous_finsetSum
    intro j _
    apply Real.continuous_exp.comp
    exact continuous_finsetSum (f := fun (k : K) (b : K -> Real) => b k * L j k) _
      (fun k _ => (continuous_apply k).mul continuous_const)
  have r := compact.exists_isMinOn ne cont.continuousOn
  exact Exists.intro r.choose (And.intro r.choose_spec.1
    (fun _ hb => r.choose_spec.2 hb))

private theorem move_weights (ha : NetworkWeights a) (k : K) {t : Real}
    (lo : 0 <= t) (hi : t <= 1) :
    NetworkWeights (fun i => (1 - t) * a i + t * pureColumn k i) := by
  refine And.intro (fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hi) (ha.1 i))
    (mul_nonneg lo ((pure_weights k).1 i))) ?_
  rw [Finset.sum_add_distrib, <- Finset.mul_sum, <- Finset.mul_sum, ha.2, (pure_weights k).2]
  ring

omit [Fintype J] in
private theorem move_row (a : K -> Real) (j : J) (k : K) (t : Real) :
    rowMix L (fun i => (1 - t) * a i + t * pureColumn k i) j =
      rowMix L a j + t * (L j k - rowMix L a j) := by
  classical
  have v : rowMix L (pureColumn k) j = L j k := by simp [rowMix, pureColumn, ite_mul]
  unfold rowMix
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, <- Finset.mul_sum]
  unfold rowMix at v
  rw [v]
  ring

private theorem slope_nonneg {f : Real -> Real} {r : Real}
    (hd : HasDerivAt f r 0) (hm : forall t, 0 <= t -> t <= 1 -> f 0 <= f t) : 0 <= r := by
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  have left : Filter.Eventually (fun t : Real => 0 < t) (nhdsWithin 0 (Set.Ioi 0)) :=
    self_mem_nhdsWithin
  have right : Filter.Eventually (fun t : Real => t <= 1) (nhdsWithin 0 (Set.Ioi 0)) :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
  apply (left.and right).mono
  intro t ht
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hm t ht.1.le ht.2))

/-- A cost minimum cannot decrease along a segment to any vertex. -/
theorem min_direction (ha : NetworkWeights a)
    (hm : forall b, NetworkWeights b -> expBill L a <= expBill L b) (k : K) :
    0 <= Finset.univ.sum fun j => Real.exp (rowMix L a j) * (L j k - rowMix L a j) := by
  let d j := L j k - rowMix L a j
  let u (j : J) (t : Real) := Real.exp (rowMix L a j + t * d j)
  have hd (j : J) : HasDerivAt (u j) (Real.exp (rowMix L a j) * d j) 0 := by
    simpa [u] using (((hasDerivAt_id' (0 : Real)).mul_const (d j)).const_add (rowMix L a j)).exp
  apply slope_nonneg (HasDerivAt.fun_sum (A := u)
    (A' := fun j => Real.exp (rowMix L a j) * d j) (fun j _ => hd j))
  intro t lo hi
  have h := hm _ (move_weights ha k lo hi)
  simp only [u, zero_mul, add_zero]
  simpa only [expBill, move_row, d] using h

/-- At a minimizer, its cost shares certify all columns at once. -/
theorem min_penalty [Nonempty J] (ha : NetworkWeights a)
    (hm : forall b, NetworkWeights b -> expBill L a <= expBill L b) (k : K) :
    penalty L (rowShare L a) k <= margin L a := by
  have h : 0 <= Finset.univ.sum fun j => rowShare L a j * (L j k - rowMix L a j) := by
    simp only [rowShare, div_mul_eq_mul_div, <- Finset.sum_div]
    exact div_nonneg (min_direction L ha hm k) (expBill_pos L a).le
  have r (j : J) : Real.log (rowShare L a j) - L j k =
      margin L a - (L j k - rowMix L a j) := by rw [log_share]; ring
  simp only [penalty, r, mul_sub (rowShare L a _) (margin L a), Finset.sum_sub_distrib]
  rw [<- Finset.sum_mul, (rowShare_weights L a).2, one_mul]
  exact sub_le_self _ h

/-- A primal and dual pair attaining equality. Together with weak duality
this gives the maximum over columns and the minimum over rows. -/
theorem price_duality [Nonempty J] [Nonempty K] :
    Exists fun a => And (NetworkWeights a) (Exists fun p =>
      And (NetworkWeights p) (margin L a = dualPrice L p)) := by
  have m := min_expBill L
  have ha := m.choose_spec.1
  have hp := rowShare_weights L m.choose
  refine Exists.intro m.choose (And.intro ha (Exists.intro _ (And.intro hp
    (le_antisymm (weak_duality L ha hp) ?_))))
  exact (Finset.sup'_le_iff _ _).mpr (fun k _ => min_penalty L ha m.choose_spec.2 k)

/-- A proposed mixture is optimal exactly when its own cost shares
certify each column. This test requires no optimizer as input. -/
theorem margin_optimal_iff [Nonempty J] [Nonempty K] (ha : NetworkWeights a) :
    (forall b, NetworkWeights b -> margin L b <= margin L a) <->
      forall k, penalty L (rowShare L a) k <= margin L a := by
  constructor
  next =>
    intro h
    apply min_penalty L ha
    intro b hb
    have q := h b hb
    unfold margin at q
    exact (Real.log_le_log_iff (expBill_pos L a) (expBill_pos L b)).mp (neg_le_neg_iff.mp q)
  next =>
    intro h b hb
    exact (weak_duality L hb (rowShare_weights L a)).trans
      ((Finset.sup'_le_iff _ _).mpr (fun k _ => h k))

/-- Every positive coordinate of an optimal mixture hits the common
certificate value. A strict column inequality forces zero mass. -/
theorem positive_column [Nonempty J] [Nonempty K] (ha : NetworkWeights a)
    (h : forall b, NetworkWeights b -> margin L b <= margin L a)
    (k : K) (hk : 0 < a k) : penalty L (rowShare L a) k = margin L a := by
  have u := (margin_optimal_iff L ha).mp h
  apply le_antisymm (u k)
  apply le_of_not_gt
  intro lt
  have t := Finset.sum_lt_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (u i) (ha.1 i))
    (Exists.intro k (And.intro (Finset.mem_univ k) (mul_lt_mul_of_pos_left lt hk)))
  rw [penalty_average L _ ha, <- Finset.sum_mul, ha.2, one_mul] at t
  simp only [log_share, add_sub_cancel_left] at t
  rw [<- Finset.sum_mul, (rowShare_weights L a).2, one_mul] at t
  exact (lt_irrefl _) t

end TensorGeometry.WeightedCut

end
