/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ErrorBudget
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepStep

/-!
# A simultaneous norm truncation for a finite sweep

A schedule starts at a finite array, rearranges open coordinates,
applies checks, and splits tiles. The output predicate can retain
any information valid for every local choice. The selected maps
are shared across the whole sum at each step.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Sweep

universe u v w

/-- A predicate on a family of correction branches and an ideal output. -/
abbrev Outputs (J : Type) (T : Type u) := (J -> T -> Real) -> (T -> Real) -> Prop

/-- A finite sweep generating the allowed outputs. The natural number
counts only split tiles. Local choices are universally quantified in
the extension rules, before selecting a witness with a norm bound. -/
inductive Schedule (b e : Real) :
    {J : Type} -> {T : Type u} -> [Fintype J] -> [Fintype T] ->
      Nat -> (J -> Nat) -> Outputs J T -> Prop where
  | start {T : Type u} [Fintype T] (y : T -> Real) {P : Outputs Unit T}
      (first : P (fun _ => y) y) (cap : frob y <= b) :
      Schedule b e 0 (fun _ => 0) P
  | change {J : Type} {T U : Type u} [Fintype J] [Fintype T] [Fintype U]
      {n : Nat} {d : J -> Nat} {P : Outputs J T} {R : Outputs J U}
      (prior : Schedule b e n d P) (p : Equiv U T)
      (step : forall a y, P a y -> R (fun j i => a j (p i)) (fun i => y (p i))) :
      Schedule b e n d R
  | check {J : Type} {I O W : Type u} {A : I -> Type u}
      [Fintype J] [Fintype I] [DecidableEq I] [Fintype O] [Fintype W]
      [forall i, Fintype (A i)] [Nonempty (Word A)]
      {n : Nat} {d : J -> Nat} {P : Outputs J (Prod W (Word A))} {R : Outputs J (Prod O W)}
      (prior : Schedule b e n d P) (V : Prod O (Word A) -> Real)
      (cap : energy V <= Fintype.card (Word A))
      (step : forall a y, P a y -> forall r, R (fun j => sweep r V (a j)) (sweep r V y)) :
      Schedule b e n d R
  | tile {J : Type} {I O W : Type u} {A : I -> Type u}
      [Fintype J] [Fintype I] [DecidableEq I] [Fintype O] [Fintype W]
      [forall i, Fintype (A i)] [Nonempty (Word A)]
      {n : Nat} {d : J -> Nat} {P : Outputs J (Prod W (Word A))}
      {R : Outputs (Prod J Bool) (Prod O W)}
      (prior : Schedule b e n d P) (Y L : Prod O (Word A) -> Real)
      (ideal : energy Y = Fintype.card (Word A))
      (small : energy L <= e ^ 2 * energy Y)
      (step : forall a y, P a y -> forall r, R (branch r Y L a) (sweep r Y y)) :
      Schedule b e (n + 1) (bump d) R

variable {J : Type} {T : Type u} [Fintype J] [Fintype T] {n : Nat}
    {d : J -> Nat} {P : Outputs J T} {b e q : Real}

/-- A legal output with the weighted norm bound for any finite schedule. -/
theorem Schedule.select (s : Schedule b e n d P) (he : 0 <= e) (hq : 0 <= q) :
    Exists fun a => Exists fun y =>
      And (P a y) (Paid q d a y ((q * e + (1 + e)) ^ n * b)) := by
  induction s with
  | start y first cap =>
    have h := paid_start q y
    exact Exists.intro _ (Exists.intro _ (And.intro first
      (And.intro h.1 (by rw [pow_zero, one_mul]; exact h.2.trans cap))))
  | change _ p step ih =>
    have h := ih.choose_spec.choose_spec
    exact Exists.intro _ (Exists.intro _ (And.intro (step _ _ h.1) (h.2.reindex p)))
  | check _ V cap step ih =>
    have h := ih.choose_spec.choose_spec
    have r := exists_check hq h.2 V cap
    exact Exists.intro _ (Exists.intro _ (And.intro (step _ _ h.1 r.choose) r.choose_spec))
  | tile _ Y L ideal small step ih =>
    have h := ih.choose_spec.choose_spec
    have r := exists_step hq he h.2 Y L ideal small
    rw [pow_succ', mul_assoc]
    exact Exists.intro _ (Exists.intro _ (And.intro (step _ _ h.1 r.choose) r.choose_spec))

/-- Entries with strictly more than the prescribed fraction of errors. -/
def discarded (n : Nat) (l : Real) (d : J -> Nat) (a : J -> T -> Real) (i : T) : Real :=
  Finset.univ.sum fun j => if l * (n : Real) < d j then a j i else 0

/-- The retained part includes equality at the cutoff. -/
def retained (n : Nat) (l : Real) (d : J -> Nat) (a : J -> T -> Real) (i : T) : Real :=
  Finset.univ.sum fun j => if (d j : Real) <= l * n then a j i else 0

omit [Fintype T] in
/-- Entrywise partition without changing the expansion on either side. -/
theorem partition (n : Nat) (l : Real) (d : J -> Nat) (a : J -> T -> Real) :
    retained n l d a + discarded n l d a = merge a := by
  funext i
  simp only [Pi.add_apply, retained, discarded, merge, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases le_or_gt (d j : Real) (l * n) with h | h
  next => simp [h, h.not_gt]
  next => simp [h, h.not_ge]

private theorem entry_bound (y : T -> Real) (i : T) : |y i| <= frob y := by
  apply le_of_sq_le_sq _ (frob_nonneg y)
  rw [sq_abs, frob_sq]
  exact Finset.single_le_sum (f := fun x => y x ^ 2)
    (fun x _ => sq_nonneg _) (Finset.mem_univ i)

/-- The weighted sum controls every entry of the signed discarded sum. -/
theorem discard_bound (hq : 1 <= q) (a : J -> T -> Real) (d : J -> Nat)
    (n : Nat) (l : Real) (i : T) :
    Real.exp (l * Real.log q) ^ n * |discarded n l d a i| <= potential q d a := by
  have pos := zero_lt_one.trans_le hq
  unfold discarded
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (pow_nonneg (Real.exp_pos _).le n)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  split
  next h =>
    refine mul_le_mul ?_ (entry_bound _ _) (abs_nonneg _) (pow_nonneg pos.le _)
    have t := mul_le_mul_of_nonneg_right h.le (Real.log_nonneg hq)
    have r := Real.exp_le_exp.mpr t
    rwa [mul_comm l (n : Real), mul_assoc, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_log pos] at r
  next =>
    rw [abs_zero, mul_zero]
    exact mul_nonneg (pow_nonneg pos.le _) (frob_nonneg _)

/-- Exponential base for a weight q and cutoff l. -/
def tailBase (e q l : Real) : Real := (q * e + (1 + e)) / Real.exp (l * Real.log q)

/-- A single realization works at every output entry. -/
theorem sweep_tail (s : Schedule b e n d P) (he : 0 <= e) (hq : 1 <= q) (l : Real) :
    Exists fun a => Exists fun y => And (P a y)
      (And (retained n l d a + discarded n l d a = y)
        (forall i, |discarded n l d a i| <= tailBase e q l ^ n * b)) := by
  have m := s.select he (zero_le_one.trans hq)
  have r := m.choose_spec.choose_spec
  refine Exists.intro _ (Exists.intro _ (And.intro r.1
    (And.intro ((partition n l d _).trans r.2.1) ?_)))
  intro i
  have h := (discard_bound hq m.choose d n l i).trans r.2.2
  have p := pow_pos (Real.exp_pos (l * Real.log q)) n
  apply le_of_mul_le_mul_right _ p
  rw [tailBase, div_pow, mul_right_comm _ b, div_mul_cancel_of_imp (fun z => (p.ne' z).elim),
    mul_comm]
  exact h

/-- The dyadic cutoff of the norm charge gives geometric decay. -/
theorem dyadic_decay (he : 0 <= e) {l : Real} (hl : WeightedCut.normCharge e < l) :
    tailBase e 2 l < 1 := by
  have h := mul_lt_mul_of_pos_right hl (Real.log_pos one_lt_two)
  rw [WeightedCut.normCharge, div_mul_cancel_of_imp
    (fun z => ((Real.log_pos one_lt_two).ne' z).elim)] at h
  have t := Real.exp_lt_exp.mpr h
  rw [Real.exp_log (by linarith : 0 < 1 + 3 * e)] at t
  unfold tailBase
  have p := Real.exp_pos (l * Real.log 2)
  apply lt_of_mul_lt_mul_right _ p.le
  rw [div_mul_cancel_of_imp (fun z => (p.ne' z).elim), one_mul]
  linarith

/-- The optimality equation for an interior weight s is
l * (1 + e + s * e) = s * e. The proof compares against every
positive weight, so it also certifies the minimum over weights at
least one whenever s is admissible. -/
theorem tailBase_min (he : 0 <= e) (hq : 0 < q) {s l : Real} (hs : 0 < s)
    (stationary : l * (s * e + (1 + e)) = s * e) :
    tailBase e s l <= tailBase e q l := by
  let x := s * e + (1 + e)
  let y := q * e + (1 + e)
  have a : 0 < x := add_pos_of_nonneg_of_pos (mul_nonneg hs.le he)
    (add_pos_of_pos_of_nonneg one_pos he)
  have b : 0 < y := add_pos_of_nonneg_of_pos (mul_nonneg hq.le he)
    (add_pos_of_pos_of_nonneg one_pos he)
  have h1 := Real.log_le_sub_one_of_pos (div_pos a b)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (mul_pos a hq) (mul_pos b hs))
  rw [Real.log_div a.ne' b.ne'] at h1
  rw [Real.log_div (mul_pos a hq).ne' (mul_pos b hs).ne',
    Real.log_mul a.ne' hq.ne', Real.log_mul b.ne' hs.ne'] at h2
  have u := mul_le_mul_of_nonneg_right h1 b.le
  have v := mul_le_mul_of_nonneg_right h2 (mul_pos b hs).le
  rw [sub_mul, sub_mul, div_mul_cancel_of_imp (fun z => (b.ne' z).elim), one_mul] at u
  rw [sub_mul, sub_mul, div_mul_cancel_of_imp (fun z => ((mul_pos b hs).ne' z).elim),
    one_mul] at v
  have r := add_le_add (mul_le_mul_of_nonneg_left u (add_nonneg zero_le_one he))
    (mul_le_mul_of_nonneg_left v he)
  have id : (1 + e) * (x - y) + e * (x * q - y * s) = 0 := by
    unfold x y
    ring
  rw [id] at r
  have eq : l * x = s * e := stationary
  have t : Real.log x - l * Real.log s <= Real.log y - l * Real.log q := by
    apply le_of_mul_le_mul_left _ (mul_pos a b)
    have delta := congrArg (fun w : Real => w * y * (Real.log q - Real.log s)) eq
    have xx : x = s * e + (1 + e) := rfl
    have d := congrArg (fun w : Real => w * y * (Real.log x - Real.log y)) xx
    linarith only [r, delta, d]
  change x / Real.exp (l * Real.log s) <= y / Real.exp (l * Real.log q)
  apply (Real.log_le_log_iff (div_pos a (Real.exp_pos _)) (div_pos b (Real.exp_pos _))).mp
  rwa [Real.log_div a.ne' (Real.exp_pos _).ne', Real.log_div b.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]

/-- Strict decay at a rational cutoff is an exact power comparison. -/
theorem decay_iff (he : 0 <= e) (hq : 0 < q) (k m : Nat) (hm : 0 < m) :
    tailBase e q ((k : Real) / m) < 1 <-> (q * e + (1 + e)) ^ m < q ^ k := by
  have pos : 0 < q * e + (1 + e) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hq.le he) (add_pos_of_pos_of_nonneg one_pos he)
  have p := Real.exp_pos ((k : Real) / m * Real.log q)
  have r : 0 < (m : Real) := Nat.cast_pos.mpr hm
  rw [tailBase, <- Real.log_lt_log_iff (div_pos pos p) one_pos,
    Real.log_div pos.ne' p.ne', Real.log_one, Real.log_exp,
    <- Real.log_lt_log_iff (pow_pos pos m) (pow_pos hq k), Real.log_pow, Real.log_pow]
  have h : (k : Real) / m * m = k := div_mul_cancel_of_imp (fun z => (r.ne' z).elim)
  have eq := congrArg (fun w : Real => w * Real.log q) h
  constructor
  next =>
    intro t
    linarith only [mul_lt_mul_of_pos_right t r, eq]
  next =>
    intro t
    apply lt_of_mul_lt_mul_right _ r.le
    linarith only [t, eq]

/-- The smallest limiting cutoff for this weight. -/
def normLimit (e q : Real) : Real :=
  Real.log (q * e + (1 + e)) / Real.log q

/-- Strictly exceeding the limiting cutoff is equivalent to decay. -/
theorem tailBase_lt (he : 0 <= e) (hq : 1 < q) (l : Real) :
    tailBase e q l < 1 <-> normLimit e q < l := by
  have p := Real.exp_pos (l * Real.log q)
  have h := Real.log_pos hq
  have pos : 0 < q * e + (1 + e) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (zero_le_one.trans hq.le) he)
      (add_pos_of_pos_of_nonneg one_pos he)
  have a : normLimit e q * Real.log q = Real.log (q * e + (1 + e)) :=
    div_mul_cancel_of_imp (fun z => (h.ne' z).elim)
  rw [tailBase, <- Real.log_lt_log_iff (div_pos pos p) one_pos, Real.log_div pos.ne' p.ne',
    Real.log_one, Real.log_exp, sub_neg, <- a]
  exact Iff.intro (fun t => lt_of_mul_lt_mul_right t h.le)
    (fun t => mul_lt_mul_of_pos_right t h)

/-- A sharp condition for simultaneous exponential norm decay, positive
divisibility rate and positive remaining mass, at any prescribed weight. -/
theorem cutoffs_iff (he : 0 <= e) (hq : 1 < q) (B Q : Nat) (hQ : 0 < Q) :
    (Exists fun l : Real => Exists fun u : Real =>
      And (tailBase e q l < 1) (And (0 < u * Q - (1 - u) * B) (l + u < 1))) <->
    (q * e + (1 + e)) ^ (B + Q) < q ^ Q := by
  have p : 0 < ((B + Q : Nat) : Real) := Nat.cast_pos.mpr (by omega)
  let z := (Q : Real) / ((B + Q : Nat) : Real)
  have eq : z * ((B + Q : Nat) : Real) = Q :=
    div_mul_cancel_of_imp (fun h => (p.ne' h).elim)
  have rate (u : Real) : 0 < u * Q - (1 - u) * B <-> 1 - z < u := by
    rw [Nat.cast_add] at p eq
    constructor
    next =>
      intro t
      apply lt_of_mul_lt_mul_right _ p.le
      linarith only [t, eq]
    next =>
      intro t
      linarith only [mul_lt_mul_of_pos_right t p, eq]
  rw [<- decay_iff he (zero_lt_one.trans hq) Q (B + Q) (by omega),
    tailBase_lt he hq]
  change _ <-> normLimit e q < z
  constructor
  next =>
    intro r
    have h := r.choose_spec.choose_spec
    have e1 := (tailBase_lt he hq _).mp h.1
    have e2 := (rate _).mp h.2.1
    linarith only [e1, e2, h.2.2]
  next =>
    intro t
    let l := (normLimit e q + z) / 2
    let u := (1 - z + (1 - l)) / 2
    refine Exists.intro l (Exists.intro u (And.intro ((tailBase_lt he hq _).mpr ?_)
      (And.intro ((rate _).mpr ?_) ?_)))
    all_goals
      dsimp [u, l]
      linarith

/-- At relative error 1/15 and precision exponents 3 and 1 the dyadic
base cannot meet both cutoffs. Weight five gives valid cutoffs 2/9
and 23/30 with explicit precision rate and remaining mass. -/
theorem strict_extension :
    And (Not (Exists fun l : Real => Exists fun u : Real =>
      And (tailBase (1 / 15) 2 l < 1) (And (0 < u * (1 : Nat) - (1 - u) * (3 : Nat))
        (l + u < 1))))
      (And (tailBase (1 / 15) 5 (2 / 9) < 1)
        (And ((23 / 30 : Real) - (1 - 23 / 30) * 3 = 1 / 15)
          ((1 : Real) - 2 / 9 - 23 / 30 = 1 / 90))) := by
  rw [cutoffs_iff (by norm_num) (by norm_num) 3 1 (by norm_num)]
  have good := (decay_iff (e := 1 / 15) (q := 5) (by norm_num) (by norm_num)
    2 9 (by norm_num)).mpr (by norm_num)
  norm_num at good
  exact And.intro (by norm_num) (And.intro good (by norm_num))

/-- For positive e, B and Q this is the optimal tilt at the limiting
admissible norm cutoff Q/(B+Q). -/
def bestWeight (e : Real) (B Q : Nat) : Real :=
  ((Q : Real) * (1 + e)) / ((B : Real) * e)

/-- For fixed physical data the entire continuous search over weights
and simultaneous strict cutoffs reduces to one power comparison.
Even when the proposed best weight is at most one, the equivalence
holds because the right side then fails. -/
theorem bestWeight_iff (he : 0 < e) {B Q : Nat} (hB : 0 < B) (hQ : 0 < Q) :
    (Exists fun q : Real => And (1 < q)
      (Exists fun l : Real => Exists fun u : Real =>
        And (tailBase e q l < 1) (And (0 < u * Q - (1 - u) * B) (l + u < 1)))) <->
      (bestWeight e B Q * e + (1 + e)) ^ (B + Q) < bestWeight e B Q ^ Q := by
  let s := bestWeight e B Q
  let l := (Q : Real) / ((B + Q : Nat) : Real)
  have p : 0 < ((B + Q : Nat) : Real) := Nat.cast_pos.mpr (by omega)
  have pp : 0 < (Q : Real) := Nat.cast_pos.mpr hQ
  have m := mul_pos (Nat.cast_pos.mpr hB : (0 : Real) < B) he
  have hs : 0 < s := div_pos (mul_pos pp (add_pos one_pos he)) m
  have st : l * (s * e + (1 + e)) = s * e := by
    have r : s * ((B : Real) * e) = (Q : Real) * (1 + e) :=
      div_mul_cancel_of_imp (fun z => (m.ne' z).elim)
    have t : l * ((B + Q : Nat) : Real) = Q :=
      div_mul_cancel_of_imp (fun z => (p.ne' z).elim)
    apply le_antisymm
    all_goals
      apply le_of_mul_le_mul_right _ p
      rw [mul_right_comm l, t, Nat.cast_add]
      linarith only [r]
  constructor
  next =>
    intro a
    have h := a.choose_spec.1
    have pos := zero_lt_one.trans h
    have r := (cutoffs_iff he.le h B Q hQ).mp a.choose_spec.2
    have t := (decay_iff he.le pos Q (B + Q) (by omega)).mpr r
    exact (decay_iff he.le hs Q (B + Q) (by omega)).mp
      ((tailBase_min he.le pos hs st).trans_lt t)
  next =>
    intro h
    have t : tailBase e s l < 1 := (decay_iff he.le hs Q (B + Q) (by omega)).mpr h
    have good : 1 < s := by
      apply lt_of_not_ge
      intro le
      have neg := mul_nonpos_of_nonneg_of_nonpos (div_pos pp p).le (Real.log_nonpos hs.le le)
      have u : Real.exp (l * Real.log s) <= 1 := Real.exp_le_one_iff.mpr neg
      have v := mul_lt_mul_of_pos_right t (Real.exp_pos (l * Real.log s))
      rw [tailBase, div_mul_cancel_of_imp (fun z => ((Real.exp_pos _).ne' z).elim)] at v
      linarith only [v, u, he, mul_pos hs he]
    exact Exists.intro s (And.intro good ((cutoffs_iff he.le good B Q hQ).mpr h))

/-- With no denominator cost there is a working weight precisely when
the relative error is below one. -/
theorem integral_cutoffs_iff (he : 0 <= e) {Q : Nat} (hQ : 0 < Q) :
    (Exists fun q : Real => And (1 < q)
      (Exists fun l : Real => Exists fun u : Real =>
        And (tailBase e q l < 1) (And (0 < u * Q - (1 - u) * (0 : Nat)) (l + u < 1)))) <->
    e < 1 := by
  have eq (q : Real) (hq : 1 < q) :
      (q * e + (1 + e)) ^ (0 + Q) < q ^ Q <-> q * e + (1 + e) < q := by
    have p := zero_lt_one.trans hq
    have a := add_pos_of_nonneg_of_pos (mul_nonneg p.le he)
      (add_pos_of_pos_of_nonneg one_pos he)
    have t : (0 : Real) < Q := Nat.cast_pos.mpr hQ
    rw [zero_add, <- Real.log_lt_log_iff (pow_pos a Q) (pow_pos p Q), Real.log_pow,
      Real.log_pow, <- Real.log_lt_log_iff a p]
    exact Iff.intro (fun h => lt_of_mul_lt_mul_left h t.le)
      (fun h => mul_lt_mul_of_pos_left h t)
  constructor
  next =>
    intro h
    have p := h.choose_spec.1
    have t := (eq _ p).mp ((cutoffs_iff he p 0 Q hQ).mp h.choose_spec.2)
    apply lt_of_mul_lt_mul_left _ (zero_lt_one.trans p).le
    linarith
  next =>
    intro h
    let s := 3 / (1 - e)
    have m := sub_pos.mpr h
    have t : s * (1 - e) = 3 := div_mul_cancel_of_imp (fun z => (m.ne' z).elim)
    have p : 1 < s := by
      apply lt_of_mul_lt_mul_right _ m.le
      linarith
    exact Exists.intro s (And.intro p ((cutoffs_iff he p 0 Q hQ).mpr
      ((eq s p).mpr (by linarith))))

/-- A zero norm error admits the dyadic choice for every positive Q. -/
theorem zero_cutoffs (B Q : Nat) (hQ : 0 < Q) :
    Exists fun l : Real => Exists fun u : Real =>
      And (tailBase 0 2 l < 1) (And (0 < u * Q - (1 - u) * B) (l + u < 1)) := by
  apply (cutoffs_iff le_rfl one_lt_two B Q hQ).mpr
  simp only [mul_zero, add_zero, zero_add, one_pow]
  apply (Real.log_lt_log_iff one_pos (pow_pos zero_lt_two Q)).mp
  rw [Real.log_one, Real.log_pow]
  exact mul_pos (Nat.cast_pos.mpr hQ) (Real.log_pos one_lt_two)

end TensorGeometry.Sweep

end
