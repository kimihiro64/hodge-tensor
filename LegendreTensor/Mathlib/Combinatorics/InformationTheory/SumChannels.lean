/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Combinatorics.InformationTheory.FiniteEntropy

/-!
# Independent encodings of a group sum

The receiver gets a proposed answer in full. Each sender sees one
addend and may use a separate randomized channel indexed by its
position. A uniform score gap forces either a large message alphabet
or a short list. All probabilities and scores are real numbers.
-/

set_option autoImplicit false

namespace FiniteChannel
noncomputable section

open Law

variable {G Y : Type} [Fintype G] [AddCommGroup G] [Fintype Y]

/-- Average score with independent local randomness.
Positions are indexed from the right starting at zero. -/
def read (C : Nat -> G -> Law Y) : List G -> (List Y -> G -> Real) -> G -> Real
  | [], F, g => F [] g
  | x :: xs, F, g => (C xs.length x).avg fun y => read C xs (fun ys => F (y :: ys)) g

omit [Fintype G] [AddCommGroup G] in
private theorem bounded (C : Nat -> G -> Law Y) (xs : List G) (F : List Y -> G -> Real)
    (hf : forall ys g, 0 <= F ys g /\ F ys g <= 1) (g : G) :
    0 <= read C xs F g /\ read C xs F g <= 1 := by
  induction xs generalizing F with
  | nil => exact hf [] g
  | cons x xs ih =>
    rw [read]
    have h (y : Y) := ih (fun ys => F (y :: ys)) (fun ys => hf _)
    let v := C xs.length x
    exact And.intro ((v.avg_const 0).ge.trans (v.mono fun y => (h y).1))
      ((v.mono (g := fun _ => 1) (fun y => (h y).2)).trans_eq (v.avg_const 1))

private def messages (C : G -> Law Y) : Law Y where
  mass y := (uniform G).avg (fun x => (C x).mass y)
  nonneg y := ((uniform G).avg_const 0).ge.trans ((uniform G).mono fun x => (C x).nonneg y)
  total := by
    unfold avg
    rw [Finset.sum_comm]
    simp only [<- Finset.mul_sum, Law.total, mul_one]

private def given (C : G -> Law Y) (y : Y) : Law G := by
  classical
  by_cases h : 0 < (messages C).mass y
  next =>
    exact {
      mass := fun x => (uniform G).mass x * (C x).mass y / (messages C).mass y
      nonneg := fun x => div_nonneg (mul_nonneg ((uniform G).nonneg _) ((C x).nonneg _)) h.le
      total := by
        simp only [div_eq_mul_inv, <- Finset.sum_mul]
        rw [<- div_eq_mul_inv]
        exact div_self h.ne' }
  next => exact uniform G

private theorem joint (C : G -> Law Y) (x : G) (y : Y) :
    (messages C).mass y * (given C y).mass x = (uniform G).mass x * (C x).mass y := by
  unfold given
  split
  next h =>
    dsimp
    field_simp
  next h =>
    have e := le_antisymm (le_of_not_gt h) ((messages C).nonneg y)
    rw [e, zero_mul]
    exact le_antisymm (mul_nonneg ((uniform G).nonneg x) ((C x).nonneg y))
      ((Finset.single_le_sum (f := fun z => (uniform G).mass z * (C z).mass y)
        (fun z _ => mul_nonneg ((uniform G).nonneg _) ((C z).nonneg _))
        (Finset.mem_univ x)).trans_eq e)

private theorem resample (C : G -> Law Y) (f : Y -> G -> Real) :
    (messages C).avg (fun y => (given C y).avg (f y)) =
      (uniform G).avg (fun x => (C x).avg (fun y => f y x)) := by
  simp only [avg, Finset.mul_sum, <- mul_assoc, joint]
  rw [Finset.sum_comm]

private theorem collision (C : G -> Law Y) :
    (messages C).avg (fun y => (given C y).avg (given C y).mass) <=
      (Fintype.card Y : Real) / Fintype.card G := by
  have h (y : Y) : (messages C).mass y * (given C y).avg (given C y).mass <=
      1 / (Fintype.card G : Real) := by
    rw [<- avg_mul]
    refine ((given C y).mono (g := fun _ => 1 / (Fintype.card G : Real)) ?_).trans_eq
      ((given C y).avg_const _)
    intro x
    rw [joint]
    exact mul_le_of_le_one_right ((uniform G).nonneg x) ((C x).mass_le y)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun y _ => h y)).trans_eq
  simp [div_eq_mul_inv]

variable {I : Type} [Fintype I]

private theorem mix_step (w : Law I) (p : I -> Law G) (v : Law G)
    (f : I -> G -> Real) (hf : forall i a, 0 <= f i a /\ f i a <= 1)
    (d r : Real) (hr : 0 <= r)
    (gap : forall b : G, Not (b = 0) ->
      d <= w.avg (fun i => (p i).avg (f i) - (p i).avg (fun a => f i (a+b)))) :
    r * (d * (1 - v.avg v.mass)) <=
      w.avg (fun i => (p i).negEnt) - w.avg (fun i => ((p i).conv v).negEnt) + r^2 := by
  classical
  let loss := fun (i : I) (x z : G) =>
    (p i).avg (f i) - (p i).avg (fun a => f i (a+(z-x)))
  have each (x : G) : d * (1 - v.mass x) <= v.avg (fun z => w.avg (fun i => loss i x z)) := by
    have e : v.avg (fun z => if z = x then 1 else 0) = v.mass x := by simp [avg]
    rw [<- e, <- v.avg_const 1, <- avg_sub, <- avg_mul]
    apply v.mono
    intro z
    by_cases h : z = x
    next => simp [h, loss, avg_const]
    next =>
      simp only [ite_eq_right h, sub_zero, mul_one]
      exact gap (z-x) (sub_ne_zero.mpr h)
  have low := v.mono each
  rw [avg_mul, avg_sub, avg_const] at low
  have eq (x : G) : v.avg (fun z => w.avg (fun i => loss i x z)) =
      w.avg (fun i => v.avg (loss i x)) := v.exchange w _
  simp only [eq] at low
  rw [exchange v w] at low
  apply (mul_le_mul_of_nonneg_left low hr).trans
  rw [<- avg_mul]
  have add (g : I -> Real) (c : Real) :
      w.avg (fun i => g i + c) = w.avg g + c := by
    simp only [avg, mul_add, Finset.sum_add_distrib, <- Finset.sum_mul, w.total, one_mul]
  rw [<- avg_sub, <- add]
  apply w.mono
  intro i
  simp only [loss, avg_sub, avg_const]
  exact mix_loss (p i) v (f i) (hf i) r hr

private theorem cost (C : G -> Law Y) (w : Law I) (p : I -> Law G)
    (f : I -> G -> Real) (hf : forall i a, 0 <= f i a /\ f i a <= 1)
    (d r : Real) (hd : 0 <= d) (hr : 0 <= r)
    (size : 2*r <= d * (1 - (Fintype.card Y : Real) / Fintype.card G))
    (gap : forall b : G, Not (b = 0) ->
      d <= w.avg (fun i => (p i).avg (f i) - (p i).avg (fun a => f i (a+b)))) :
    r^2 <= w.avg (fun i => (p i).negEnt) -
      (w.prod (messages C)).avg (fun iy => ((p iy.1).conv (given C iy.2)).negEnt) := by
  have h := (messages C).mono fun y => mix_step w p (given C y) f hf d r hr gap
  have add (g : Y -> Real) (c : Real) :
      (messages C).avg (fun y => g y + c) = (messages C).avg g + c := by
    simp only [avg, mul_add, Finset.sum_add_distrib, <- Finset.sum_mul, Law.total, one_mul]
  rw [avg_mul, avg_mul, avg_sub, avg_const, add, avg_sub, avg_const] at h
  have l := size.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (collision C) 1) hd)
  rw [prod_avg, exchange w (messages C)]
  linarith only [h, mul_le_mul_of_nonneg_left l hr]

private theorem transfer (C : Nat -> G -> Law Y) (w : Law I) (p : I -> Law G)
    (F : I -> List Y -> G -> Real) (xs : List G) (b : G) (d : Real)
    (gap : forall x : G, d <= w.avg (fun i => (p i).avg (fun a =>
      read C (x :: xs) (F i) (a + (x :: xs).sum) -
      read C (x :: xs) (F i) (a + (x :: xs).sum + b)))) :
    d <= (w.prod (messages (C xs.length))).avg (fun iy =>
      ((p iy.1).conv (given (C xs.length) iy.2)).avg (fun a =>
        read C xs (fun ys => F iy.1 (iy.2 :: ys)) (a + xs.sum) -
        read C xs (fun ys => F iy.1 (iy.2 :: ys)) (a + xs.sum + b))) := by
  have h := (uniform G).mono gap
  rw [avg_const, exchange (uniform G) w] at h
  rw [prod_avg]
  apply h.trans
  apply w.mono
  intro i
  simp only [conv_avg, resample, List.sum_cons, read, add_assoc, <- avg_sub]
  apply (uniform G).mono
  intro x
  rw [exchange (p i) (C xs.length x)]

set_option maxHeartbeats 800000 in
-- The induction changes the product of message types and the convolution at each step.
private theorem steps (C : Nat -> G -> Law Y) (n : Nat) (d r : Real)
    (hd : 0 <= d) (hr : 0 <= r)
    (size : 2*r <= d * (1 - (Fintype.card Y : Real) / Fintype.card G))
    (w : Law I) (p : I -> Law G) (F : I -> List Y -> G -> Real)
    (hf : forall i ys g, 0 <= F i ys g /\ F i ys g <= 1)
    (gap : forall xs : List G, xs.length = n -> forall b : G, Not (b = 0) ->
      d <= w.avg (fun i => (p i).avg (fun a =>
        read C xs (F i) (a + xs.sum) - read C xs (F i) (a + xs.sum + b)))) :
    (n : Real) * r^2 <= w.avg (fun i => (p i).negEnt) + Real.log (Fintype.card G) := by
  induction n generalizing I with
  | zero =>
    have h := w.mono (fun i => (p i).negEnt_lower)
    rw [avg_const] at h
    simpa only [Nat.cast_zero, zero_mul] using (neg_le_iff_add_nonneg.mp h)
  | succ n ih =>
    let zeros := List.replicate (n+1) (0 : G)
    have h := cost (C n) w p (fun i => read C zeros (F i))
      (fun i => bounded C zeros (F i) (hf i)) d r hd hr size (by
        intro b hb
        have a := gap zeros (by simp [zeros]) b hb
        have e : zeros.sum = 0 := by simp [zeros]
        simpa only [e, add_zero, avg_sub] using a)
    have tail := ih (w.prod (messages (C n)))
      (fun iy => (p iy.1).conv (given (C n) iy.2))
      (fun iy ys => F iy.1 (iy.2 :: ys)) (fun iy ys => hf _ _) (by
        intro xs len b hb
        have a := transfer C w p F xs b d fun x => gap (x :: xs) (by simp [len]) b hb
        simpa only [len] using a)
    rw [Nat.cast_succ]
    linarith only [tail, h]

/-- Information bound for independent randomized encodings of a group sum.
For an alphabet at most half the group, one can take r equal to a
quarter of the score gap. No computational restrictions are placed
on the decoder. -/
theorem sum_bound (C : Nat -> G -> Law Y) (F : List Y -> G -> Real)
    (hf : forall ys g, 0 <= F ys g /\ F ys g <= 1) (n : Nat)
    (d r : Real) (hd : 0 <= d) (hr : 0 <= r)
    (size : 2*r <= d * (1 - (Fintype.card Y : Real) / Fintype.card G))
    (gap : forall xs : List G, xs.length = n -> forall b : G, Not (b = 0) ->
      d <= read C xs F xs.sum - read C xs F (xs.sum + b)) :
    (n : Real) * r^2 <= Real.log (Fintype.card G) := by
  classical
  have h := steps C n d r hd hr size (point ()) (fun _ => point (0 : G)) (fun _ => F)
    (fun _ => hf) (by
      intro xs len b hb
      simpa only [point_avg, zero_add] using gap xs len b hb)
  rw [point_avg] at h
  exact h.trans (add_le_of_nonpos_left (negEnt_nonpos _))

end
end FiniteChannel
