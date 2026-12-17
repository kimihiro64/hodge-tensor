/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TriangleWire

/-!
# Triangle codes on the full grid

Each label consists of an initial point and a step. The three
wire symbols carry the three terms of the progression and the
squared length of the step. Consistency forces a midpoint among
steps with equal squared lengths. The extra tag has a polynomial
cost in the side length and dimension, charged separately below.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

/-- All pairs of initial points and steps, without a layer selection. -/
abbrev GridLabel (n m : Nat) := Prod (Fin n -> Fin m) (Fin n -> Fin m)

/-- Each symbol has room for a point and a squared length. -/
abbrev GridWire (n m : Nat) := Prod (Fin n -> Fin (3*m)) (Fin (n*m^2+1))

variable {n m : Nat}

private def energy (x : Fin n -> Fin m) : Nat :=
  Finset.univ.sum fun a => (x a).val ^ 2

private theorem energy_bound (x : Fin n -> Fin m) : energy x < n*m^2+1 := by
  apply Nat.lt_succ_of_le
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => Nat.pow_le_pow_left (x a).isLt.le 2)
  simpa [energy] using h

/-- The index t selects the first, second or third term. -/
def gridSymbol (t : Fin 3) (p : GridLabel n m) : GridWire n m :=
  (fun a => Fin.mk ((p.1 a).val + t.val * (p.2 a).val) (by
    have h := Nat.mul_le_mul_right (p.2 a).val (show t.val <= 2 from Nat.le_of_lt_succ t.isLt)
    have h1 := (p.1 a).isLt
    have h2 := (p.2 a).isLt
    omega), Fin.mk _ (energy_bound p.2))

private theorem strict_mid (x y z : Nat) (h : x + y = z + z) (ne : Not (x = y)) :
    2*z^2 < x^2+y^2 := by
  have H : (x : Int) + y = z + z := by omega
  have N : Not ((x : Int)-y = 0) := by omega
  have E := congrArg (fun t : Int => t^2) H
  apply Int.ofNat_lt.mp
  push_cast
  linarith only [E, sq_pos_of_ne_zero N]

private theorem rigid {x y z : Fin n -> Fin m} (h : forall a,
    (x a).val + (y a).val = (z a).val + (z a).val)
    (e : energy x = energy y) (f : energy y = energy z) :
    x = y /\ y = z := by
  have le (a : Fin n) (_ : Membership.mem Finset.univ a) :
      2 * (z a).val^2 <= (x a).val^2 + (y a).val^2 := by
    by_cases q : (x a).val = (y a).val
    case neg => exact (strict_mid _ _ _ (h a) q).le
    have j := h a
    have w : (y a).val = (z a).val := by omega
    rw [q, w, two_mul]
  have first : x = y := by
    funext a
    apply Fin.ext
    by_contra ne
    have t := Finset.sum_lt_sum le
      (Exists.intro a (And.intro (Finset.mem_univ a) (strict_mid _ _ _ (h a) ne)))
    rw [<- Finset.mul_sum, Finset.sum_add_distrib] at t
    change 2 * energy z < energy x + energy y at t
    rw [e, f, two_mul] at t
    exact (lt_irrefl _) t
  refine And.intro first ?_
  funext a
  apply Fin.ext
  have s := h a
  rw [first] at s
  omega

/-- The three wire checks force a single common label. The argument
    also covers empty label types and dimension zero. -/
theorem grid_sync (p q r : GridLabel n m)
    (j : gridSymbol 1 p = gridSymbol 1 q)
    (k : gridSymbol 2 q = gridSymbol 2 r)
    (i : gridSymbol 0 r = gridSymbol 0 p) :
    p = q /\ q = r := by
  have ij (a : Fin n) := congrArg Fin.val (congrFun (congrArg Prod.fst j) a)
  have ik (a : Fin n) := congrArg Fin.val (congrFun (congrArg Prod.fst k) a)
  have ii (a : Fin n) := congrArg Fin.val (congrFun (congrArg Prod.fst i) a)
  change forall a, (p.1 a).val + 1 * (p.2 a).val = (q.1 a).val + 1 * (q.2 a).val at ij
  change forall a, (q.1 a).val + 2 * (q.2 a).val = (r.1 a).val + 2 * (r.2 a).val at ik
  change forall a, (r.1 a).val + 0 * (r.2 a).val = (p.1 a).val + 0 * (p.2 a).val at ii
  have midpoint (a : Fin n) :
      (p.2 a).val + (q.2 a).val = (r.2 a).val + (r.2 a).val := by
    have a1 := ij a
    have a2 := ik a
    have a3 := ii a
    omega
  have en1 : energy p.2 = energy q.2 := congrArg Fin.val (congrArg Prod.snd j)
  have en2 : energy q.2 = energy r.2 := congrArg Fin.val (congrArg Prod.snd k)
  have eq := rigid midpoint en1 en2
  have pq : p.1 = q.1 := by
    funext a
    apply Fin.ext
    have h := ij a
    rw [eq.1] at h
    omega
  have qr : q.1 = r.1 := by
    funext a
    apply Fin.ext
    have h := ik a
    rw [eq.2] at h
    omega
  exact And.intro (Prod.ext pq eq.1) (Prod.ext qr eq.2)

/-- The two symbols at one reader determine the entire label. -/
theorem triangle_code_card {J K : Type v} [Fintype J] [Fintype K] (i j k : K -> J)
    (sync : forall p q r, j p = j q -> k q = k r -> i r = i p -> p = q /\ q = r) :
    Fintype.card K <= Fintype.card J ^ 2 := by
  have inj : Function.Injective (fun x => (i x, j x)) := by
    intro p q h
    exact (sync p q q (congrArg Prod.snd h) rfl (congrArg Prod.fst h).symm).1
  simpa only [Fintype.card_prod, pow_two] using Fintype.card_le_of_injective _ inj

private theorem grid_base (n : Nat) : n+1 <= 3^n := by
  induction n with
  | zero => exact le_refl 1
  | succ n h =>
    rw [pow_succ]
    omega

/-- For side length m = 3^n the label has m^(2n) choices.
    Each wire, including the squared-length tag, has at most
    m^(n+4) choices. -/
theorem grid_sizes (n : Nat) :
    let m := 3^n
    Fintype.card (GridLabel n m) = m^(2*n) /\
      Fintype.card (GridWire n m) <= m^(n+4) := by
  let m := 3^n
  have side : n+1 <= m := grid_base n
  have one : 1 <= m^2 := by
    have a := Nat.pow_le_pow_left (show 1 <= m by omega) 2
    simpa only [one_pow] using a
  have tag : n*m^2+1 <= m*m^2 := by
    have z := Nat.mul_le_mul_right (m^2) side
    rw [add_mul, one_mul] at z
    exact le_trans (Nat.add_le_add_left one _) z
  have size : (3*m)^n * (n*m^2+1) <= m^(n+4) := by
    refine le_trans (Nat.mul_le_mul_left _ tag) (le_of_eq ?_)
    rw [mul_pow, pow_add]
    change m * m^n * (m*m^2) = m^n * m^4
    ring
  refine And.intro ?_ ?_
  next =>
    simp only [GridLabel, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, two_mul, pow_add]
  next =>
    simp only [GridWire, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact size

/-- A cap on this one grid forces a finite, fully charged inequality.
    Both label and wire sizes are counted before taking logarithms. -/
theorem grid_charge {D P : Real} (hp : 0 <= P) {n : Nat} (hn : 0 < n)
    (cap : D * Real.log (Fintype.card (GridLabel n (3^n))) <=
      P * Real.log (Fintype.card (GridWire n (3^n)))) :
    2 * n * D <= ((n : Real) + 4) * P := by
  let m : Nat := 3^n
  have side : n+1 <= m := grid_base n
  have two : 1 < (m : Real) := Nat.one_lt_cast.mpr (by omega)
  have big : 0 < (Fintype.card (GridWire n m) : Real) := by
    simp only [GridWire, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have mp : 0 < m := by omega
    positivity
  have rate := Real.log_le_log big (Nat.cast_le.mpr (grid_sizes n).2)
  have val := cap.trans (mul_le_mul_of_nonneg_left rate hp)
  have log (t : Nat) : Real.log ((m^t : Nat) : Real) = t * Real.log (m : Real) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [(grid_sizes n).1, log (2*n), log (n+4), Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_ofNat] at val
  apply le_of_mul_le_mul_right _ (Real.log_pos two)
  change D * (2 * (n : Real) * Real.log m) <= P * (((n : Real) + 4) * Real.log m) at val
  linarith only [val]

/-- Exact test for a price inequality over all nonempty finite
    alphabets and all synchronized triples of wire symbols. The
    converse is witnessed by the full grids. -/
theorem triangle_codes_iff {D P : Real} (hd : 0 <= D) (hp : 0 <= P) :
    (forall {J K : Type} [Fintype J] [Fintype K] [Nonempty J] [Nonempty K]
      (i j k : K -> J), (forall p q r, j p = j q -> k q = k r -> i r = i p ->
        p = q /\ q = r) ->
      D * Real.log (Fintype.card K) <= P * Real.log (Fintype.card J)) <->
    2*D <= P := by
  constructor
  case mp =>
    intro test
    have finite (t : Nat) (ht : 0 < t) : 2 * t * D <= ((t : Real)+4)*P := by
      apply grid_charge hp ht
      exact test (gridSymbol 0) (gridSymbol 1) (gridSymbol 2) grid_sync
    by_contra! h
    have pos := sub_pos.mpr h
    have e := exists_nat_gt (4*P/(2*D-P))
    have ht : 0 < e.choose := Nat.cast_pos.mp
      ((div_nonneg (mul_nonneg (by linarith) hp) pos.le).trans_lt e.choose_spec)
    have bad := mul_lt_mul_of_pos_right e.choose_spec pos
    have eq : 4*P/(2*D-P)*(2*D-P) = 4*P := ((div_eq_iff pos.ne').mp rfl).symm
    rw [eq] at bad
    linarith only [finite _ ht, bad]
  case mpr =>
    intro cap J K _ _ _ _ i j k sync
    have pos : 0 < (Fintype.card K : Real) := Nat.cast_pos.mpr Fintype.card_pos
    have size := Real.log_le_log pos (Nat.cast_le.mpr (triangle_code_card i j k sync))
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at size
    have nonneg := Real.log_nonneg (show (1 : Real) <= Fintype.card J from
      Nat.one_le_cast.mpr Fintype.card_pos)
    have h := mul_le_mul_of_nonneg_left size hd
    rw [<- mul_assoc, mul_comm D 2] at h
    exact h.trans (mul_le_mul_of_nonneg_right cap nonneg)

/-- The half-perimeter bound for any three sites of one spectral
    point, over any field. The only asymptotic step is the finite
    test in triangle_codes_iff. -/
theorem triangle_label_le {S : Type u} [Fintype S] {F : Type w} [Field F]
    (f : RingHom (Classes.{u, v, w} S F) NNReal)
    (hf : Monotone f) {a : Real} (ha : 0 <= a) (x y z : S) :
    2 * labelPrice f a (fun s => s = x \/ s = y \/ s = z) <=
      wireDist f a x y + wireDist f a y z + wireDist f a z x := by
  have cost (p q : S) : 0 <= wireDist f a p q :=
    (labelPrice_bounds f hf ha _ p (Or.inl rfl)).1
  have d := (labelPrice_bounds f hf ha (fun s => s = x \/ s = y \/ s = z) x (Or.inl rfl)).1
  refine (triangle_codes_iff d (add_nonneg (add_nonneg (cost x y) (cost y z)) (cost z x))).mp ?_
  intro J K _ _ _ _ i j k sync
  let lift := fun (b : K -> J) (p : ULift.{v} K) => ULift.up.{v} (b p.down)
  have coherent (p q r : ULift.{v} K) (u : lift j p = lift j q)
      (v1 : lift k q = lift k r) (w1 : lift i r = lift i p) : p = q /\ q = r := by
    have eq := sync p.down q.down r.down (congrArg ULift.down u)
      (congrArg ULift.down v1) (congrArg ULift.down w1)
    exact And.intro (congrArg ULift.up eq.1) (congrArg ULift.up eq.2)
  have h := triangle_wire_price f hf ha x y z (ULift.up.{v} (Classical.arbitrary J))
    (ULift.up.{v} (Classical.arbitrary K)) _ _ _ coherent
  simpa only [Fintype.card_ulift] using h

end TensorGeometry.Classes

end
