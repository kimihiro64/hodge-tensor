/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Rationality from the leading Hankel determinants

The last invertible leading block determines a recurrence. The first
failure of that recurrence would give a larger invertible block, using
only the original leading determinants and no shifted minors.
-/

set_option autoImplicit false

namespace Matrix

variable {K : Type*} [Field K]

private theorem last_nonzero_ge {r s : Nat} (h : r <= s) (a : Nat -> K)
    (hu : IsUnit (Matrix.of fun i j : Fin r => a (i.val + j.val)))
    (v : Fin (s+1) -> K) (hv : Not (v = 0))
    (hz : (Matrix.of fun i j : Fin (s+1) => a (i.val + j.val)).mulVec v = 0) :
    _root_.Exists fun j : Fin (s+1) => And (r <= Fin.val j) (Not (v j = 0)) := by
  by_contra hn
  have tail (j : Fin (s+1)) (hj : r <= j.val) : v j = 0 := by
    by_contra hne
    exact hn (_root_.Exists.intro j (And.intro hj hne))
  let w : Nat -> K := fun j => if hj : j < s+1 then v (Fin.mk j hj) else 0
  have hw (j : Fin (s+1)) : w j.val = v j := by simp only [w, dite_eq_left j.isLt]
  let z : Fin r -> K := fun j => w j.val
  have hz' : (Matrix.of fun i j : Fin r => a (i.val + j.val)).mulVec z = 0 := by
    funext i
    let g (j : Nat) := a (i.val + j) * w j
    change (Finset.univ.sum fun j : Fin r => g j.val) = 0
    rw [Fin.sum_univ_eq_sum_range g]
    have he : (Finset.range r).sum g = (Finset.range (s+1)).sum g := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hj'
      rw [Finset.mem_range] at hj
      have hge := le_of_not_gt (mt Finset.mem_range.mpr hj')
      dsimp only [g, w]
      rw [dite_eq_left hj, tail (Fin.mk j hj) hge, mul_zero]
    rw [he, <- Fin.sum_univ_eq_sum_range]
    simpa only [g, hw, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply] using
      congrFun hz (Fin.mk i.val (by omega))
  have he : z = 0 := mulVec_injective_of_isUnit hu (hz'.trans (mulVec_zero _).symm)
  apply hv
  funext j
  by_cases hj : j.val < r
  next => exact (hw j).symm.trans (congrFun he (Fin.mk j.val hj))
  next => exact tail j (le_of_not_gt hj)

private theorem no_first_defect (a : Nat -> K) (r : Nat)
    (hu : IsUnit (Matrix.of fun i j : Fin r => a (i.val + j.val)))
    (hsing : forall n, r < n ->
      (Matrix.of fun i j : Fin n => a (i.val + j.val)).det = 0)
    (c : Fin r -> K)
    (hbase : forall t, t < r ->
      a (t+r) = Finset.univ.sum fun i : Fin r => c i * a (t+i.val)) :
    forall t, a (t+r) = Finset.univ.sum fun i : Fin r => c i * a (t+i.val) := by
  classical
  let w (t : Nat) := a (t+r) - Finset.univ.sum fun i : Fin r => c i * a (t+i.val)
  suffices hall : forall t, w t = 0 from fun t => sub_eq_zero.mp (hall t)
  by_contra hbad
  obtain hbad := Classical.not_forall.mp hbad
  let s := Nat.find hbad
  have hs : Not (w s = 0) := Nat.find_spec hbad
  have before (j : Nat) (hj : j < s) : w j = 0 :=
    Classical.byContradiction (Nat.find_min hbad hj)
  have hrs : r <= s := le_of_not_gt fun h => hs (sub_eq_zero.mpr (hbase s h))
  refine _root_.Exists.elim (exists_mulVec_eq_zero_iff.mpr (hsing (s+1) (by omega)))
    (fun v hv => ?_)
  let I := Finset.univ.filter fun j : Fin (s+1) => Not (v j = 0)
  have hI : I.Nonempty := by
    refine _root_.Exists.elim (last_nonzero_ge hrs a hu v hv.1 hv.2) (fun j hj => ?_)
    exact _root_.Exists.intro j (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hj.2))
  let k := I.max' hI
  have hk : Not (v k = 0) := (Finset.mem_filter.mp (I.max'_mem hI)).2
  have le_k (j : Fin (s+1)) (hj : Not (v j = 0)) : j.val <= k.val :=
    Finset.le_max' I j (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hj))
  have hrk : r <= k.val := by
    refine _root_.Exists.elim (last_nonzero_ge hrs a hu v hv.1 hv.2) (fun j hj => ?_)
    exact hj.1.trans (le_k j hj.2)
  let t := s - k.val
  have row (l : Nat) (hl : l <= r) :
      (Finset.univ.sum fun j : Fin (s+1) => a (t+j.val+l) * v j) = 0 := by
    have hrow := congrFun hv.2 (Fin.mk (t+l) (by dsimp [t]; omega))
    simpa only [Nat.add_right_comm t l, Matrix.mulVec, Matrix.of_apply,
      dotProduct, Pi.zero_apply] using hrow
  have vanish : (Finset.univ.sum fun j : Fin (s+1) => w (t+j.val) * v j) = 0 := by
    simp only [w, sub_mul, Finset.sum_sub_distrib, row r le_rfl, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [<- Finset.mul_sum]
    rw [Finset.sum_eq_zero (fun i _ => by rw [row i.val (le_of_lt i.isLt), mul_zero])]
    exact sub_zero _
  rw [Finset.sum_eq_single k] at vanish
  next =>
    rw [show t+k.val = s by dsimp [t]; omega] at vanish
    exact (mul_ne_zero hs hk) vanish
  next =>
    intro j _ hj
    by_cases hj' : v j = 0
    next => rw [hj', mul_zero]
    have hlt : j.val < k.val := lt_of_le_of_ne (le_k j hj') (fun e => hj (Fin.ext e))
    rw [before _ (by dsimp [t]; omega), zero_mul]
  next => simp

/-- Eventual vanishing of the leading Hankel determinants yields a
single recurrence valid from the very first coefficient. -/
theorem recurrence_of_eventual_hankel_zero (a : Nat -> K) (N : Nat)
    (h : forall n, N <= n ->
      (Matrix.of fun i j : Fin n => a (i.val + j.val)).det = 0) :
    _root_.Exists fun r : Nat => _root_.Exists fun c : Fin r -> K =>
      forall j, a (j+r) = Finset.univ.sum fun i : Fin r => c i * a (j+i.val) := by
  classical
  let good (r : Nat) := Not ((Matrix.of fun i j : Fin r => a (i.val + j.val)).det = 0)
  have hzero : good 0 := by simp [good]
  let r := Nat.findGreatest good N
  have hr : good r := Nat.findGreatest_spec (Nat.zero_le N) hzero
  let A := Matrix.of fun i j : Fin r => a (i.val + j.val)
  have hu : IsUnit A := (A.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hr)
  refine _root_.Exists.intro r ?_
  refine _root_.Exists.elim ((mulVec_surjective_iff_isUnit.mpr hu) (fun i => a (i.val+r)))
    (fun c hc => _root_.Exists.intro c ?_)
  refine no_first_defect a r hu ?_ c ?_
  next =>
    intro n hn
    by_cases hle : N <= n
    next => exact h n hle
    exact Classical.byContradiction
      (Nat.findGreatest_is_greatest hn (le_of_not_ge hle))
  next =>
    intro t ht
    simpa only [A, mulVec, of_apply, dotProduct, mul_comm] using
      (congrFun hc (Fin.mk t ht)).symm

/-- The denominator obtained from a recurring sequence has constant
term one. The proof constructs the numerator by truncating the product at the
recurrence length. -/
theorem powerSeries_quotient_of_recurrence (a : Nat -> K) {r : Nat} (c : Fin r -> K)
    (h : forall j, a (j+r) = Finset.univ.sum fun i : Fin r => c i * a (j+i.val)) :
    _root_.Exists fun Q : Polynomial K => And (Q.coeff 0 = 1)
      (_root_.Exists fun P : Polynomial K => (Q : PowerSeries K) * PowerSeries.mk a = P) := by
  let Q : Polynomial K := 1 - Finset.univ.sum fun i : Fin r =>
    Polynomial.C (c i) * Polynomial.X ^ (r-i.val)
  let z := PowerSeries.mk a
  have hQ : (Q : PowerSeries K) = 1 - Finset.univ.sum fun i : Fin r =>
      PowerSeries.C (c i) * PowerSeries.X ^ (r-i.val) := by
    dsimp only [Q]
    rw [Polynomial.coe_sub, Polynomial.coe_one, <- Polynomial.coeToPowerSeries.ringHom_apply,
      map_sum]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, Polynomial.coe_C]
  refine _root_.Exists.intro Q (And.intro ?_
    (_root_.Exists.intro (PowerSeries.trunc r ((Q : PowerSeries K) * z)) ?_))
  next =>
    rw [<- Polynomial.coeff_coe, hQ, PowerSeries.coeff_zero_eq_constantCoeff,
      map_sub, map_one, map_sum]
    rw [Finset.sum_eq_zero, sub_zero]
    intro i _
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
  apply PowerSeries.ext
  intro m
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  by_cases hm : m < r
  next => rw [ite_eq_left hm]
  rw [ite_eq_right hm, hQ, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, PowerSeries.coeff_mk]
  apply sub_eq_zero.mpr
  have ht := h (m-r)
  rw [Nat.sub_add_cancel (le_of_not_gt hm)] at ht
  refine ht.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
    PowerSeries.coeff_mk, show m - (r-i.val) = m-r+i.val by omega]

/-- Kronecker's criterion in the direction from leading determinants
to rationality of the formal generating series. -/
theorem powerSeries_quotient_of_eventual_hankel_zero (a : Nat -> K) (N : Nat)
    (h : forall n, N <= n ->
      (Matrix.of fun i j : Fin n => a (i.val + j.val)).det = 0) :
    _root_.Exists fun Q : Polynomial K => And (Q.coeff 0 = 1)
      (_root_.Exists fun P : Polynomial K => (Q : PowerSeries K) * PowerSeries.mk a = P) := by
  refine _root_.Exists.elim (recurrence_of_eventual_hankel_zero a N h) (fun _ hr => ?_)
  exact _root_.Exists.elim hr (fun c hc => powerSeries_quotient_of_recurrence a c hc)

end Matrix
