/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ReaderPrices

/-!
# Exact certificates for shared binary labels

One site reads every label. All alphabets are powers of two, represented
by independent binary labels. Clear the denominator of rational bit
budgets by raising the price to that power. Row and site certificates
then use only natural numbers, even when a net budget is negative.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u w

variable {S : Type u} {F : Type w} [Fintype S] [Field F] [Nontrivial S]
    {I L : Type*} [Fintype I] [Fintype L]

/-- The product representing one row, with explicit widths in bits. -/
def bitRow (F : Type w) [Field F] (readers : L -> S -> Bool)
    (width powers : L -> Nat) : Classes.{u, 0, w} S F :=
  Finset.univ.prod fun j =>
    ofTensor (shared F (fun s => readers j s = true) (0 : Fin 2)) ^ (width j * powers j)

/-- The number of independent bits visible at a site. -/
def rowBits (readers : L -> S -> Bool) (width powers : L -> Nat) (s : S) : Nat :=
  Finset.univ.sum fun j => if readers j s then width j * powers j else 0

/-- A complete reader supplies the profile needed by both price tests. -/
theorem bitRow_profile (F : Type w) [Field F] (readers : L -> S -> Bool)
    (width powers : L -> Nat) (o : S) (full : forall j, readers j o = true) :
    ReaderProfile o (bitRow F readers width powers)
      (fun s => 2 ^ rowBits readers width powers s) := by
  let Y := fun j => ofTensor (shared F (fun s => readers j s = true) (0 : Fin 2))
  let d := fun j s => if readers j s then 2 else 1
  have t (j) : ReaderProfile o (Y j) (d j) := by
    have h := readerProfile_shared F (fun s => readers j s = true) (0 : Fin 2) (full j)
    simpa [Y, d, Fintype.card_fin] using h
  have eq (s : S) : (Finset.univ.prod fun j => d j s ^ (width j * powers j)) =
      2 ^ rowBits readers width powers s := by
    unfold rowBits
    rw [<- Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro j _
    cases h : readers j s <;> simp [d, h]
  rw [<- funext eq]
  exact readerProfile_prod t Finset.univ (fun j => width j * powers j)

/-- A charge paid on all sites is a scalar multiple of the tensor. -/
theorem readerProfile_scalar (F : Type w) [Field F] (o : S) (n : Nat) :
    ReaderProfile o ((2 : Classes.{u, 0, w} S F) ^ n) (fun _ => 2 ^ n) := by
  have h := readerProfile_shared F (fun _ : S => True) (0 : Fin 2) (o := o) trivial
  have e : shared F (fun _ : S => True) (0 : Fin 2) = diagonal S F (Fin 2) := by
    unfold shared
    simp only [ite_true]
    exact pushId _
  have t : ofTensor (diagonal S F (Fin 2)) = (2 : Classes.{u, 0, w} S F) := by
    have g := labelCard S F (Fin 2)
    rw [Fintype.card_fin, Nat.cast_ofNat] at g
    exact g
  rw [e, t] at h
  simpa using h.pow n

/-- Convert a finite product of powers to a sum of bit counts. -/
private theorem product_bits {M : Type*} [CommMonoid M] (b : M) (d k : I -> Nat) :
    Finset.univ.prod (fun i => (b ^ d i) ^ k i) =
      b ^ Finset.univ.sum (fun i => d i * k i) := by
  simp only [<- pow_mul, Finset.prod_pow_eq_pow_sum]

variable (readers : L -> S -> Bool) (width : L -> Nat) (powers : I -> L -> Nat)
    (q : Nat) (charges budgets : I -> Nat)

/-- Total bits at one site after clearing the denominator and paying
    all charges. This expression is executable independently of the field. -/
def paidBits (i : I) (s : S) : Nat :=
  charges i + rowBits readers width (powers i) s * q

/-- A fully integral certificate for the exact simultaneous threshold.
    For positive q the unscaled net budgets are (budgets - charges)/q
    bits. The multiplicative scale c acts on the q-th power. -/
theorem dyadic_scale_iff (F : Type w) [Field F] (o : S)
    (full : forall j, readers j o = true) (m : I -> Nat) (k : S -> Nat)
    (M K H R : Nat) (hm : Finset.univ.sum m = M) (hk : Finset.univ.sum k = K)
    (hg : (Finset.univ.sum fun i => budgets i * m i) = H)
    (pm : 0 < M) (pk : 0 < K)
    (low : forall s, R <= Finset.univ.sum fun i =>
      paidBits readers width powers q charges i s * m i)
    (high : forall i,
      (Finset.univ.sum fun s => paidBits readers width powers q charges i s * k s) * M
        + H * K <= (budgets i * M + R) * K) (c : NNReal) :
    (Exists fun f : RingHom (Classes.{u, 0, w} S F) NNReal =>
      And (Monotone f) (forall i, 2 ^ charges i * f (bitRow F readers width (powers i)) ^ q
        <= c * 2 ^ budgets i)) <-> (2 : NNReal) ^ R <= c ^ M * 2 ^ H := by
  let X := fun i => (2 : Classes.{u, 0, w} S F) ^ charges i *
    bitRow F readers width (powers i) ^ q
  let E := paidBits readers width powers q charges
  let D := fun i s => 2 ^ E i s
  let B := fun i => (2 : NNReal) ^ budgets i
  have t (i) : ReaderProfile o (X i) (D i) := by
    have h := (readerProfile_scalar F o (charges i)).mul
      ((bitRow_profile F readers width (powers i) o full).pow q)
    simpa only [X, D, E, paidBits, pow_add, pow_mul] using h
  have g : Finset.univ.prod (fun i => B i ^ m i) = 2 ^ H := by
    unfold B
    rw [product_bits, hg]
  have l (s) : (2 : Nat) ^ R <= Finset.univ.prod fun i => D i s ^ m i := by
    unfold D
    rw [product_bits]
    exact Nat.pow_le_pow_right (by decide) (low s)
  have h (i) :
      (Finset.univ.prod fun s => (D i s : NNReal) ^ k s) ^ M * ((2 : NNReal) ^ H) ^ K
        <= (B i ^ M * ((2 ^ R : Nat) : NNReal)) ^ K := by
    simp only [D, B, Nat.cast_pow, Nat.cast_ofNat]
    rw [product_bits, <- pow_mul, <- pow_mul, <- pow_add, <- pow_mul, <- pow_add, <- pow_mul]
    exact pow_le_pow_right' one_le_two (high i)
  have th := reader_scale_iff t B Finset.univ m k (2 ^ R) M K (2 ^ H)
    hm hk g pm pk (pow_pos two_pos H) l h c
  simpa only [X, B, map_mul, map_pow, map_ofNat, Nat.cast_pow, Nat.cast_ofNat] using th

end TensorGeometry.Classes

end
