/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Analysis.Matrix.FiniteReadout
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Limiting rank along tangent arcs

A common analytic numerator in two variables is evaluated at points
(u, z * u^m) and divided by u^k. Finite limits along the arcs lie in
the span of the first k / m + 1 powers of z. Different samples can
approach the origin at unrelated speeds, even within one column.
-/

set_option autoImplicit false

open Filter

namespace Matrix

variable {K : Type*} [NontriviallyNormedField K]

private theorem limit_coefficient {I : Type*} [Fintype I]
    (u : Nat -> K) (hu : Tendsto u atTop (nhds 0)) (hn : forall n, Not (u n = 0))
    (k : Nat) (d : I -> Nat) (a : I -> K) (b : K)
    (h : Tendsto (fun n => (Finset.univ.sum fun i => a i * u n ^ d i) / u n ^ k)
      atTop (nhds b)) :
    b = Finset.univ.sum fun i => if d i = k then a i else 0 := by
  have hlim (e : I -> Nat) (c : I -> K) :
      Tendsto (fun n => Finset.univ.sum fun i => c i * u n ^ e i) atTop
        (nhds (Finset.univ.sum fun i => if e i = 0 then c i else 0)) := by
    apply tendsto_finsetSum
    intro i _
    by_cases he : e i = 0
    case pos => simp [he]
    case neg => simpa [he] using (hu.pow (e i)).const_mul (c i)
  induction k generalizing d a with
  | zero =>
    simp only [pow_zero, div_one] at h
    exact tendsto_nhds_unique h (hlim d a)
  | succ k ih =>
    have hzero : (Finset.univ.sum fun i => if d i = 0 then a i else 0) = 0 := by
      have ht := h.mul (hu.pow (k+1))
      simp only [Nat.succ_ne_zero, Ne, not_false_eq_true, zero_pow, mul_zero] at ht
      refine tendsto_nhds_unique (hlim d a) (ht.congr' (Eventually.of_forall ?_))
      intro n
      have hn' := hn n
      field_simp
    let e (i : I) := d i - 1
    let c (i : I) := if d i = 0 then 0 else a i
    have heq (n : Nat) : (Finset.univ.sum fun i => a i * u n ^ d i) =
        (Finset.univ.sum fun i => c i * u n ^ e i) * u n := by
      rw [Finset.sum_mul, <- add_zero (Finset.univ.sum fun i => c i * u n ^ e i * u n),
        <- hzero, <- Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases hd : d i with
      | zero => simp [c, hd]
      | succ j => simp [c, e, hd, pow_succ, mul_assoc]
    have ht : Tendsto (fun n => (Finset.univ.sum fun i => c i * u n ^ e i) / u n ^ k)
        atTop (nhds b) := by
      refine h.congr' (Eventually.of_forall ?_)
      intro n
      have hn' := hn n
      rw [heq, pow_succ]
      field_simp
    rw [ih e c ht]
    apply Finset.sum_congr rfl
    intro i _
    cases hd : d i <;> simp [e, c, hd]

private theorem limit_partial_sum {f : Prod K K -> K}
    {p : FormalMultilinearSeries K (Prod K K) K} (hf : HasFPowerSeriesAt f p 0)
    (u : Nat -> K) (hu : Tendsto u atTop (nhds 0)) (hn : forall n, Not (u n = 0))
    (z : K) (hz : Norm.norm z <= 1) (m k : Nat) (hm : 0 < m) (b : K)
    (h : Tendsto (fun n => f (u n, z * u n ^ m) / u n ^ k) atTop (nhds b)) :
    Tendsto (fun n => p.partialSum (k+1) (u n, z * u n ^ m) / u n ^ k)
      atTop (nhds b) := by
  refine Exists.elim (hf.isBigO_sub_partialSum_pow (k+1)).exists_pos (fun C hc => ?_)
  let x (n : Nat) : Prod K K := (u n, z * u n ^ m)
  have hx : Tendsto x atTop (nhds 0) := by
    change Tendsto (fun n => (u n, z * u n ^ m)) atTop (nhds (0, 0))
    simpa [zero_pow (Nat.ne_of_gt hm)] using hu.prodMk_nhds ((hu.pow m).const_mul z)
  have rem : Tendsto (fun n => (f (x n) - p.partialSum (k+1) (x n)) / u n ^ k)
      atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh : Tendsto (fun n => C * Norm.norm (u n)) atTop (nhds 0) := by
      simpa using hu.norm.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    have hlt : forall n : Nat, 0 < Norm.norm (u n) := fun n => norm_pos_iff.mpr (hn n)
    filter_upwards [hx.eventually hc.2.bound, hu.norm.eventually (gt_mem_nhds
      (show Norm.norm (0 : K) < 1 by simp))] with n hb hsmall
    have hmax : Norm.norm (x n) = Norm.norm (u n) := by
      rw [Prod.norm_def, max_eq_left]
      change Norm.norm (z * u n ^ m) <= Norm.norm (u n)
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hz).trans
        (pow_le_of_le_one (norm_nonneg _) hsmall.le (Nat.ne_of_gt hm))
    simp only [zero_add, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
      hmax] at hb
    rw [norm_div, norm_pow, div_eq_mul_inv]
    apply le_trans (mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)))
    rw [pow_succ]
    have hne := (hlt n).ne'
    apply le_of_eq
    field_simp
  have ht := h.sub rem
  simp only [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro n
  simp [x, sub_div]

private theorem expand_arc {n : Nat}
    (p : MultilinearMap K (fun _ : Fin n => Prod K K) K) (x t : K) (m : Nat) :
    p (fun _ => (x, t * x ^ m)) =
      Finset.univ.sum (fun s : Finset (Fin n) =>
        p (fun i => if Membership.mem s i then (0,1) else (1,0)) * t ^ s.card *
          x ^ (s.card * m + (n - s.card))) := by
  let a := fun _ : Fin n => ((0, t * x ^ m) : Prod K K)
  let b := fun _ : Fin n => ((x, 0) : Prod K K)
  have hv : (fun _ : Fin n => (x, t * x ^ m)) = a + b := by
    funext i
    simp [a, b, Prod.mk_add_mk]
  rw [hv, p.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  let c (i : Fin n) : K := if Membership.mem s i then t * x ^ m else x
  let v (i : Fin n) : Prod K K := if Membership.mem s i then (0,1) else (1,0)
  have hp : s.piecewise a b = fun i => HSMul.hSMul (c i) (v i) := by
    funext i
    by_cases h : Membership.mem s i <;> simp [Finset.piecewise, a, b, c, v, h]
  have hp1 : Finset.univ.filter (fun i => Membership.mem s i) = s := by
    ext
    simp
  have hp2 : Finset.univ.filter (fun i => Not (Membership.mem s i)) = (Finset.univ \ s) := by
    ext
    simp
  rw [hp, p.map_smul_univ, smul_eq_mul]
  dsimp only [c]
  rw [Finset.prod_ite, hp1, hp2, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
    Fintype.card_fin, mul_pow, <- pow_mul, Nat.mul_comm m, pow_add]
  rw [mul_comm _ (p v)]
  simp only [mul_assoc, v]

/-- On the arcs (u, z * u^m) with |z| at most one, all finite sequential
limits of f / u^k agree with a single polynomial of degree at most k / m.
Its coefficients are independent of the sequence, the label and the limit. -/
theorem exists_arc_limit_coefficients {f : Prod K K -> K} (hf : AnalyticAt K f 0)
    (m k : Nat) (hm : 0 < m) :
    Exists fun a : Fin (k / m + 1) -> K =>
      forall (z : K), Norm.norm z <= 1 -> forall (u : Nat -> K),
      Tendsto u atTop (nhds 0) -> (forall n, Not (u n = 0)) ->
      forall b : K, Tendsto (fun n => f (u n, z * u n ^ m) / u n ^ k) atTop (nhds b) ->
      b = Finset.univ.sum (fun j => a j * z ^ j.val) := by
  refine Exists.elim hf (fun p hp => ?_)
  let I := Sigma (fun n : Fin (k + 1) => Finset (Fin n.val))
  let d (i : I) := i.snd.card * m + (i.fst.val - i.snd.card)
  let c (i : I) := p i.fst.val (fun l => if Membership.mem i.snd l then (0,1) else (1,0))
  refine Exists.intro (fun j => Finset.univ.sum fun i : I =>
    if d i = k then (if i.snd.card = j.val then c i else 0) else 0) ?_
  intro z hz u hu hn b h
  have ht := limit_partial_sum hp u hu hn z hz m k hm b h
  have heq (x : K) : p.partialSum (k+1) (x, z * x ^ m) =
      Finset.univ.sum (fun i : I => c i * z ^ i.snd.card * x ^ d i) := by
    unfold FormalMultilinearSeries.partialSum
    rw [<- Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro n _
    exact expand_arc (p n.val).toMultilinearMap x z m
  simp only [heq] at ht
  rw [limit_coefficient u hu hn k d (fun i => c i * z ^ i.snd.card) b ht]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (k / m + 1))))]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : d i = k
  case neg => simp [hi]
  have hle : i.snd.card <= k / m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    exact le_trans (Nat.le_add_right _ _) (le_of_eq hi)
  let j : Fin (k / m + 1) := Fin.mk i.snd.card (Nat.lt_succ_of_le hle)
  rw [Finset.sum_eq_single j]
  next => simp [j, hi]
  next =>
    intro l _ hne
    have hd : Not (i.snd.card = l.val) := fun hval => hne (Fin.ext hval.symm)
    simp [hd]
  next => simp

variable {I J : Type*} [Fintype J]

/-- Even when every entry is sampled along its own sequence, the matrix of
limits has rank at most the number of surviving powers of the label. -/
theorem rank_le_of_arc_limits (f : I -> Prod K K -> K)
    (hf : forall i, AnalyticAt K (f i) 0)
    (m k : Nat) (hm : 0 < m) (z : J -> K) (hz : forall j, Norm.norm (z j) <= 1)
    (u : I -> J -> Nat -> K) (hu : forall i j, Tendsto (u i j) atTop (nhds 0))
    (hn : forall i j n, Not (u i j n = 0)) (M : Matrix I J K)
    (h : forall i j, Tendsto (fun n =>
      f i (u i j n, z j * u i j n ^ m) / u i j n ^ k) atTop (nhds (M i j))) :
    M.rank <= k / m + 1 := by
  classical
  choose a ha using fun i => exists_arc_limit_coefficients (hf i) m k hm
  let A : Matrix I (Fin (k / m + 1)) K := Matrix.of a
  let B : Matrix (Fin (k / m + 1)) J K := Matrix.of fun r j => z j ^ r.val
  have heq : M = A * B := by
    ext i j
    exact ha i (z j) (hz j) (u i j) (hu i j) (hn i j) (M i j) (h i j)
  rw [heq]
  simpa only [Fintype.card_fin] using (rank_mul_le_left A B).trans A.rank_le_card_width

/-- Decoding a scalar diagonal to entrywise error below its norm divided
by the number of labels requires pole order at least (N - 1) * m. -/
theorem le_pole_order_of_arc_recovery [DecidableEq J] (f : J -> Prod K K -> K)
    (hf : forall i, AnalyticAt K (f i) 0)
    (m k : Nat) (hm : 0 < m) (z : J -> K) (hz : forall j, Norm.norm (z j) <= 1)
    (u : J -> J -> Nat -> K) (hu : forall i j, Tendsto (u i j) atTop (nhds 0))
    (hn : forall i j n, Not (u i j n = 0)) (M : Matrix J J K)
    (h : forall i j, Tendsto (fun n =>
      f i (u i j n, z j * u i j n ^ m) / u i j n ^ k) atTop (nhds (M i j)))
    (b : K) (e : Real)
    (herr : forall i j, Norm.norm ((if i = j then b else 0) - M i j) <= e)
    (he : (Fintype.card J : Real) * e < Norm.norm b) :
    (Fintype.card J - 1) * m <= k := by
  have hfull : Fintype.card J <= M.rank :=
    le_of_not_gt fun hr => he.not_ge (norm_scalar_le_of_rank_lt M b e hr herr)
  have hsize := hfull.trans (rank_le_of_arc_limits f hf m k hm z hz u hu hn M h)
  exact (Nat.le_div_iff_mul_le hm).mp (Nat.sub_le_iff_le_add.mpr hsize)

end Matrix
