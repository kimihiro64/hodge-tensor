/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.JointTemplates

/-!
# Packing separated words in a list of operator templates

One template can have large matching eigenspaces for at most one
well-separated word. A common direct sum picked by the determinant
test then gives a bound on the total dimension of ordinary eigenspaces.
No commutation or diagonalizability of the letters is assumed.
-/

set_option autoImplicit false

open Module

namespace Matrix.Joint
noncomputable section

variable {F I J B X : Type} [Field F] [Fintype I] [Fintype B] {d : J -> Nat}

/-- Total dimension of the ordinary eigenspaces for the indicated alphabet,
summed over the letters of one template. -/
def covered (T : Templates F I d) (c : B -> F) (j : J) : Nat :=
  Finset.univ.sum (fun i => Finset.univ.sum (fun y => multiplicity T j i (c y)))

/-- The part of this dimension assigned to a prescribed word. -/
def matching (T : Templates F I d) (c : B -> F) (j : J) (w : I -> B) : Nat :=
  Finset.univ.sum (fun i => multiplicity T j i (c (w i)))

omit [Fintype I] in
private theorem sum_le (T : Templates F I d) (c : B -> F) (inj : Function.Injective c)
    (j : J) (i : I) :
    Finset.univ.sum (fun b => multiplicity T j i (c b)) <= d j := by
  simpa only [Module.finrank_pi, Fintype.card_fin, multiplicity] using
    Module.End.PolynomialTest.sum_finrank_eigen_le (T j i) c inj

theorem covered_le (T : Templates F I d) (c : B -> F) (inj : Function.Injective c) (j : J) :
    covered T c j <= Fintype.card I * d j := by
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => sum_le T c inj j i)).trans_eq
  simp

omit [Fintype B] in
private theorem overlap [Finite B] [DecidableEq B] (T : Templates F I d) (c : B -> F)
    (inj : Function.Injective c) (j : J) (u v : I -> B) :
    matching T c j u + matching T c j v <=
      (Fintype.card I + Finset.univ.sum (fun i => if u i = v i then 1 else 0)) * d j := by
  letI := Fintype.ofFinite B
  have point (i : I) : multiplicity T j i (c (u i)) + multiplicity T j i (c (v i)) <=
      (1 + if u i = v i then 1 else 0) * d j := by
    let f := fun b => multiplicity T j i (c b)
    have h := sum_le T c inj j i
    change Finset.univ.sum f <= d j at h
    have l : f (u i) <= d j :=
      (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans h
    by_cases e : u i = v i
    next =>
      rw [<- e, ite_eq_left rfl]
      change f (u i) + f (u i) <= (1+1) * d j
      omega
    next =>
      have a : f (u i) <= (Finset.univ.erase (v i)).sum f :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr (And.intro e (Finset.mem_univ _)))
      rw [ite_eq_right e, add_zero, one_mul]
      exact ((Nat.add_le_add_right a (f (v i))).trans_eq
        (Finset.sum_erase_add _ f (Finset.mem_univ _))).trans h
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [Finset.sum_add_distrib, <- Finset.sum_mul, Finset.sum_add_distrib] at h
  simpa only [matching, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using h

/-- Total ordinary eigenspace dimension in a selected sum. -/
theorem budget (T : Templates F I d) (c : B -> F) (w : I -> B)
    {n r : Nat} (b : Fin n -> J)
    (h : forall i y, Not (y = w i) ->
      Finset.univ.sum (fun k => multiplicity T (b k) i (c y)) <= r) :
    Finset.univ.sum (fun k => covered T c (b k)) <=
      Finset.univ.sum (fun k => matching T c (b k) w) +
        Fintype.card I * (Fintype.card B * r) := by
  classical
  have one (i : I) :
      Finset.univ.sum (fun k => Finset.univ.sum
        (fun y => multiplicity T (b k) i (c y))) <=
        Finset.univ.sum (fun k => multiplicity T (b k) i (c (w i))) + Fintype.card B * r := by
    rw [Finset.sum_comm]
    let f := fun y => Finset.univ.sum (fun k => multiplicity T (b k) i (c y))
    have g (y : B) : f y <= (if y = w i then f y else 0) + r := by
      by_cases e : y = w i
      next => simp [e]
      next =>
        rw [ite_eq_right e, zero_add]
        exact h i y e
    have z := Finset.sum_le_sum (s := Finset.univ) (fun y _ => g y)
    rw [Finset.sum_add_distrib] at z
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] using z
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i)
  rw [Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset (Fin n)))] at total
  simpa only [covered, matching, Finset.sum_const, Finset.card_univ, smul_eq_mul] using total

variable [Fintype X] [Fintype J] [DecidableEq B]

omit [Fintype B] in
private theorem scarce [Finite B] {t : Nat} (T : Templates F (Fin (8 * t)) d)
    (c : B -> F) (inj : Function.Injective c) (w : X -> Fin (8*t) -> B)
    (far : forall x y, Not (x = y) ->
      Finset.univ.sum (fun i => if w x i = w y i then 1 else 0) < 6*t)
    (few : Fintype.card J < Fintype.card X) :
    Exists fun x => forall j, matching T c j (w x) <= 7*t*d j := by
  by_contra! no
  let f := fun x => Classical.choose (no x)
  have hf (x : X) : 7*t*d (f x) < matching T c (f x) (w x) := Classical.choose_spec (no x)
  have injf : Function.Injective f := by
    intro x y e
    by_contra ne
    have h := overlap T c inj (f x) (w x) (w y)
    rw [Fintype.card_fin] at h
    have u := hf y
    rw [<- e] at u
    nlinarith only [u, hf x, h, Nat.mul_le_mul_right (d (f x)) (far x y ne).le]
  exact (not_le.mpr few) (Fintype.card_le_of_injective f injf)

/-- When the template list is shorter than the code, some word forces
an ordinary eigenspace deficit on a whole sum, even after passage to
Zariski closure. The same bound on wrong eigenvalues holds for every
letter in that sum. -/
theorem scarce_budget {t m r : Nat} (T : Templates F (Fin (8 * t)) d)
    (c : B -> F) (inj : Function.Injective c) (w : X -> Fin (8*t) -> B)
    (far : forall x y, Not (x = y) ->
      Finset.univ.sum (fun i => if w x i = w y i then 1 else 0) < 6*t)
    (few : Fintype.card J < Fintype.card X)
    (S : X -> Selection J)
    (h : forall x, inClosure T r (S x) (fun i =>
      HSMul.hSMul (c (w x i)) (1 : Matrix (Fin m) (Fin m) F))) :
    Exists fun x => Exists fun n : Nat => Exists fun b : Fin n -> J =>
      S x n b /\ Finset.univ.sum (fun k => d (b k)) = m /\
      (forall i y, Not (y = w x i) ->
        Finset.univ.sum (fun k => multiplicity T (b k) i (c y)) <= r) /\
      Finset.univ.sum (fun k => covered T c (b k)) <=
        7*t*m + 8*t*(Fintype.card B * r) := by
  refine Exists.elim (scarce T c inj w far few) fun x hx => ?_
  refine Exists.elim (simultaneous T r c inj (w x) (h x)) fun n hn => ?_
  refine Exists.elim hn fun b hb => ?_
  refine Exists.intro x (Exists.intro n (Exists.intro b
    (And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2 ?_)))))
  have z := budget T c (w x) b hb.2.2
  rw [Fintype.card_fin] at z
  have l := Finset.sum_le_sum (s := Finset.univ) fun k _ => hx (b k)
  rw [<- Finset.mul_sum, hb.2.1] at l
  exact z.trans (Nat.add_le_add_right l _)

/-- At relative error at most one over sixteen times the alphabet size,
a short template list requires a permitted sum missing at least one
sixteenth of the total ordinary eigenspace dimension. -/
theorem packing {t m r : Nat} (hm : 0 < m) (T : Templates F (Fin (8 * t)) d)
    (c : B -> F) (inj : Function.Injective c) (w : X -> Fin (8*t) -> B)
    (far : forall x y, Not (x = y) ->
      Finset.univ.sum (fun i => if w x i = w y i then 1 else 0) < 6*t)
    (small : 16 * Fintype.card B * r <= m)
    (S : X -> Selection J)
    (h : forall x, inClosure T r (S x) (fun i =>
      HSMul.hSMul (c (w x i)) (1 : Matrix (Fin m) (Fin m) F))) :
    Fintype.card X <= Fintype.card J \/
      Exists fun x => Exists fun n : Nat => Exists fun b : Fin n -> J =>
        S x n b /\ Finset.univ.sum (fun k => d (b k)) = m /\
        2 * Finset.univ.sum (fun k => covered T c (b k)) <= 15*t*m /\
        Exists fun k => 0 < d (b k) /\ 2 * covered T c (b k) <= 15*t*d (b k) := by
  by_cases plenty : Fintype.card X <= Fintype.card J
  next => exact Or.inl plenty
  next =>
    right
    refine Exists.elim (scarce_budget T c inj w far (lt_of_not_ge plenty) S h) fun x ha => ?_
    refine Exists.elim ha fun n hn => Exists.elim hn fun b hb => ?_
    have lost : 2 * Finset.univ.sum (fun k => covered T c (b k)) <= 15*t*m := by
      nlinarith only [hb.2.2.2, Nat.mul_le_mul_left t small]
    refine Exists.intro x (Exists.intro n (Exists.intro b
      (And.intro hb.1 (And.intro hb.2.1 (And.intro lost ?_)))))
    by_contra! no
    have le (k : Fin n) (_ : Membership.mem Finset.univ k) :
        15*t*d (b k) <= 2 * covered T c (b k) := by
      rcases Nat.eq_zero_or_pos (d (b k)) with e | p
      next => simp [e]
      next => exact (no k p).le
    have somePos : Exists fun k => 0 < d (b k) := by
      by_contra! neg
      have zero (k : Fin n) : d (b k) = 0 := Nat.eq_zero_of_le_zero (neg k)
      have u := hb.2.1
      simp [zero] at u
      omega
    refine Exists.elim somePos fun k hk => ?_
    have a := Finset.sum_lt_sum le (Exists.intro k
      (And.intro (Finset.mem_univ k) (no k hk)))
    rw [<- Finset.mul_sum, hb.2.1, <- Finset.mul_sum] at a
    exact (not_lt.mpr lost) a

end
end Matrix.Joint
