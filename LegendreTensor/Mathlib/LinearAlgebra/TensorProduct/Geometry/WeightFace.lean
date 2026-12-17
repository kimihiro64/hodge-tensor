/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PlacedComparison

/-!
# Minimum total weight faces of tensors

A weight depends only on the local basis index. When every nonzero
coefficient has total weight at least c, retaining just the coefficients
of weight c does not increase any ordinary spectral evaluation. The
proof uses finite projections and repeated squaring over the original
field. No interpolation or field size condition is needed.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {S : Type u} [Fintype S] {F : Type w} [Field F]
    {A : S -> Type v} [forall i, Fintype (A i)]

/-- Keep the coefficients of the prescribed total integer weight. -/
def weightPart (W : forall i, A i -> Int) (c : Int) (T : Tensor F A) : Tensor F A :=
  fun x => if Finset.univ.sum (fun i => W i (x i)) = c then T x else 0

open Classical in
private def piece (W : forall i, A i -> Int) (T : Tensor F A) (d : S -> Int) : Tensor F A :=
  fun x => if (fun i => W i (x i)) = d then T x else 0

private theorem piece_le (W : forall i, A i -> Int) (T : Tensor F A) (d : S -> Int) :
    ofTensor (piece W T d) <= ofTensor T := by
  classical
  let f : LocalMap F A A := fun i y x => if W i y = d i then identity F A i y x else 0
  refine Exists.intro f ?_
  change act f T = piece W T d
  funext y
  by_cases h : (fun i => W i (y i)) = d
  case pos =>
    have eq (i : S) : W i (y i) = d i := congrFun h i
    have k (x : (i : S) -> A i) : kernel f y x = kernel (identity F A) y x := by
      simp only [kernel, f, eq, ite_true]
    rw [piece, ite_eq_left h]
    simpa only [act, k] using congrFun (actIdentity T) y
  case neg =>
    have e : Exists fun i => Not (W i (y i) = d i) := by
      by_contra hn
      exact h (funext (fun i => Classical.byContradiction (fun hi => hn (Exists.intro i hi))))
    have k (x : (i : S) -> A i) : kernel f y x = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ e.choose)
      exact ite_eq_right e.choose_spec
    rw [piece, ite_eq_right h]
    simp only [act, k, zero_mul, Finset.sum_const_zero]

/-- A finite bound for any weight slice. Each tuple of local weights
    contributes at most one copy of the original class. -/
theorem weightPart_bound (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f)
    (W : forall i, A i -> Int) (c : Int) (T : Tensor F A)
    (M : Nat) (hM : forall i x, abs (W i x) <= (M : Int)) :
    (f (ofTensor (weightPart W c T)) : Real) <=
      ((2*(M : Real)+1)^Fintype.card S) * (f (ofTensor T) : Real) := by
  classical
  let D := Finset.Icc (-(M : Int)) M
  let L := Fintype.piFinset (fun _ : S => D)
  let J := L.filter (fun d => Finset.univ.sum d = c)
  have count : L.card = (2*M+1)^Fintype.card S := by
    have d : D.card = 2*M+1 := by unfold D; rw [Int.card_Icc]; omega
    unfold L
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, d]
  have eq : weightPart W c T = J.sum (piece W T) := by
    funext x
    have mem : Membership.mem L (fun i => W i (x i)) :=
      Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (abs_le.mp (hM i (x i))))
    rw [Finset.sum_apply]
    simp only [piece, Finset.sum_ite_eq, J, Finset.mem_filter, mem, true_and, weightPart]
  rw [eq]
  have le := hf (ofTensor_sum_le J (piece W T))
  rw [map_sum] at le
  have h := Finset.sum_le_sum (s := J) (fun d _ => hf (piece_le W T d))
  rw [Finset.sum_const, nsmul_eq_mul] at h
  have card : J.card <= (2*M+1)^Fintype.card S :=
    (Finset.card_le_card (Finset.filter_subset _ L)).trans count.le
  have v := NNReal.coe_le_coe.mpr (le.trans h)
  rw [NNReal.coe_mul, NNReal.coe_natCast] at v
  exact v.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (NNReal.coe_nonneg _))

private def squareWeight (W : forall i, A i -> Int) (i : S) (x : Prod (A i) (A i)) : Int :=
  W i x.1 + W i x.2

omit [forall i, Fintype (A i)] in
private theorem square_min (W : forall i, A i -> Int) (c : Int) (T : Tensor F A)
    (lower : forall x, Not (T x = 0) -> c <= Finset.univ.sum (fun i => W i (x i))) :
    forall y, Not (tensor T T y = 0) ->
      c+c <= Finset.univ.sum (fun i => squareWeight W i (y i)) := by
  intro y h
  have l := lower (fun i => (y i).1) (fun e => h (by rw [tensor, e, zero_mul]))
  have r := lower (fun i => (y i).2) (fun e => h (by rw [tensor, e, mul_zero]))
  simp only [squareWeight, Finset.sum_add_distrib]
  exact add_le_add l r

omit [forall i, Fintype (A i)] in
/-- At a minimum, the selected part of a square is the square of
    the selected part. Larger and smaller weights cannot cancel. -/
private theorem square_part (W : forall i, A i -> Int) (c : Int) (T : Tensor F A)
    (lower : forall x, Not (T x = 0) -> c <= Finset.univ.sum (fun i => W i (x i))) :
    weightPart (squareWeight W) (c+c) (tensor T T) =
      tensor (weightPart W c T) (weightPart W c T) := by
  funext y
  let l := fun i => (y i).1
  let r := fun i => (y i).2
  simp only [weightPart, tensor, squareWeight, Finset.sum_add_distrib]
  by_cases hl : T l = 0
  case pos => unfold l at hl; simp only [hl, ite_self, zero_mul]
  by_cases hr : T r = 0
  case pos => unfold r at hr; simp only [hr, ite_self, mul_zero]
  have left := lower l hl
  have right := lower r hr
  unfold l at left
  unfold r at right
  split_ifs <;> first | rfl | exfalso; omega | simp only [zero_mul, mul_zero]

private theorem pow_bound {a b : Real} (ha : 0 <= a) (h : a <= b) (n : Nat) :
    a^n <= b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih h ha (pow_nonneg (ha.trans h) n)

private theorem bound_pow (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f)
    (n : Nat) : forall {B : S -> Type v} [forall i, Fintype (B i)]
      (W : forall i, B i -> Int) (c : Int) (T : Tensor F B) (M : Nat),
      (forall i x, abs (W i x) <= (M : Int)) ->
      (forall x, Not (T x = 0) -> c <= Finset.univ.sum (fun i => W i (x i))) ->
      (f (ofTensor (weightPart W c T)) : Real) ^ (2^n : Nat) <=
        (((2 : Real)^n * (2*M+1))^Fintype.card S) * (f (ofTensor T) : Real) ^ (2^n : Nat) := by
  induction n with
  | zero =>
    intro B _ W c T M hM _
    simpa only [pow_zero, pow_one, one_mul] using weightPart_bound f hf W c T M hM
  | succ n ih =>
    intro B _ W c T M hM lo
    have step (i : S) (y : Prod (B i) (B i)) :
        abs (squareWeight W i y) <= ((M+M : Nat) : Int) := by
      rw [squareWeight, Nat.cast_add]
      exact (abs_add_le _ _).trans (add_le_add (hM _ _) (hM _ _))
    have l := ih (squareWeight W) (c+c) (tensor T T) (M+M) step (square_min W c T lo)
    have sq (U : Tensor F B) :
        (f (ofTensor (tensor U U)) : Real) = (f (ofTensor U) : Real)^2 := by
      change (f (ofTensor U * ofTensor U) : Real) = _
      rw [map_mul, NNReal.coe_mul, pow_two]
    rw [square_part W c T lo, sq, sq, <- pow_mul, <- pow_mul] at l
    rw [pow_succ' (2 : Nat)]
    refine l.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (NNReal.coe_nonneg _) _))
    have m : 0 <= (M : Real) := Nat.cast_nonneg _
    apply pow_bound (mul_nonneg (pow_nonneg zero_le_two _)
      (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one))
    rw [pow_succ, Nat.cast_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [m]) (pow_nonneg zero_le_two _)

/- A polynomial overhead on the dyadic powers disappears exactly. -/
private theorem remove_overhead (x y B : Real) (hy : 0 <= y) (hB : 1 <= B) (k : Nat)
    (est : forall n : Nat, x ^ (2^n : Nat) <= ((2 : Real)^n * B)^k * y ^ (2^n : Nat)) :
    x <= y := by
  apply le_of_not_gt
  intro bad
  have yp : 0 < y := by
    apply lt_of_le_of_ne hy
    intro h
    have e := est 0
    rw [<- h, pow_zero, pow_one, pow_one, mul_zero] at e
    exact bad.not_ge (e.trans hy)
  have xp := yp.trans bad
  have bp := zero_lt_one.trans_le hB
  let d := Real.log x - Real.log y
  let C := k * (2 * Real.log 2 + Real.log B)
  have dp : 0 < d := sub_pos.mpr (Real.log_lt_log yp bad)
  have big := pow_unbounded_of_one_lt (C/d) (show (1 : Real) < 2 from one_lt_two)
  let m := big.choose
  have tm : C < (2 : Real)^m * d := by
    have z := mul_lt_mul_of_pos_right big.choose_spec dp
    rw [show C/d*d = C from ((div_eq_iff dp.ne').mp rfl).symm] at z
    exact z
  have l (n : Nat) :
      (2 : Real)^n * d <= k * (n * Real.log 2 + Real.log B) := by
    have e := Real.log_le_log (pow_pos xp _) (est n)
    have p := mul_pos (pow_pos (show (0 : Real) < 2 from zero_lt_two) n) bp
    rw [Real.log_mul (pow_pos p k).ne' (pow_pos yp _).ne', Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_mul (pow_pos zero_lt_two n).ne' bp.ne',
      Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at e
    unfold d
    linarith only [e]
  have growth (n : Nat) : (n : Real) + 1 <= (2 : Real)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      linarith only [ih, show (0 : Real) <= n from Nat.cast_nonneg _]
  have r := l (m+m)
  rw [pow_add, Nat.cast_add] at r
  have cm : (m : Real) <= (2 : Real)^m := by linarith only [growth m]
  have one : 1 <= (2 : Real)^m := by
    linarith only [growth m, show (0 : Real) <= m from Nat.cast_nonneg _]
  have upper : k * (((m : Real)+m)*Real.log 2 + Real.log B) <= (2 : Real)^m * C := by
    unfold C
    rw [mul_left_comm ((2 : Real)^m)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right cm (Real.log_nonneg one_le_two),
      mul_le_mul_of_nonneg_right one (Real.log_nonneg hB)]
  have q := r.trans upper
  rw [mul_assoc] at q
  exact tm.not_ge (le_of_mul_le_mul_left q (pow_pos zero_lt_two _))

/-- Retaining the minimum total weight cannot increase a monotone
    spectral point. Weights may have either sign, the field is arbitrary,
    and the threshold need only be a lower bound on nonzero entries. -/
theorem weightPart_le (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f)
    (W : forall i, A i -> Int) (c : Int) (T : Tensor F A)
    (lower : forall x, Not (T x = 0) -> c <= Finset.univ.sum (fun i => W i (x i))) :
    f (ofTensor (weightPart W c T)) <= f (ofTensor T) := by
  classical
  have b := Finite.bddAbove_range (fun p : Sigma A => (W p.1 p.2).natAbs)
  have size (i : S) (x : A i) : abs (W i x) <= (b.choose : Int) := by
    rw [<- Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (b.choose_spec (Exists.intro (Sigma.mk i x) rfl))
  apply NNReal.coe_le_coe.mp
  exact remove_overhead _ _ (2*(b.choose : Real)+1) (NNReal.coe_nonneg _)
    (le_add_of_nonneg_left (mul_nonneg zero_le_two (Nat.cast_nonneg _))) (Fintype.card S)
    (fun n => bound_pow f hf n W c T b.choose size lower)

end TensorGeometry.Classes

end
