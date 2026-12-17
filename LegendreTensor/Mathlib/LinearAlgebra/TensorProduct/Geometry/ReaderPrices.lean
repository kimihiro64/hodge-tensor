/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ReaderPacking
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SitePrices

/-!
# Exact price tests for families with one complete reader

The same word profile supplies a packing lower bound and upper
bounds on all singleton cuts. This makes the word tests necessary
as well as sufficient. Matched integral weights on rows and sites
certify the optimal common budget scale without taking roots.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {S : Type u} {F : Type w} [Fintype S] [Field F] [Nontrivial S]
    {o : S} {a b : Classes.{u, v, w} S F} {d e : S -> Nat}

/-- Widths from a common reader that also dominate the singleton cut ranks. -/
def ReaderProfile (o : S) (a : Classes.{u, v, w} S F) (d : S -> Nat) : Prop :=
  And (ReaderCode o a d) (forall s, sitePoint s a <= (d s : NNReal))

open Classical in
/-- A label contributes its cardinality at each reader and one elsewhere. -/
theorem readerProfile_shared (F : Type w) [Field F] {J : Type v} [Fintype J]
    (P : S -> Prop) (z : J) (ho : P o) :
    ReaderProfile o (ofTensor (shared F P z)) (fun s => if P s then Fintype.card J else 1) := by
  refine And.intro (readerCode_shared F P z ho) ?_
  intro s
  dsimp only
  by_cases hs : P s
  case pos =>
    rw [ite_eq_left hs]
    have t := sitePoint_mono s (shared_le_card (F := F) P z)
    rwa [map_natCast] at t
  case neg =>
    rw [ite_eq_right hs, sitePoint_apply]
    apply Nat.cast_le.mpr
    exact shared_cut_le_one P (fun t => t = s) z (fun t h => by rw [h]; exact hs)

/-- The empty product has unit width at all sites. -/
theorem readerProfile_one (F : Type w) [Field F] (o : S) :
    ReaderProfile o (1 : Classes.{u, v, w} S F) (fun _ => 1) :=
  And.intro (readerCode_one F o) (by intro s; simp)

/-- A common complete reader survives independent products. -/
theorem ReaderProfile.mul (x : ReaderProfile o a d) (y : ReaderProfile o b e) :
    ReaderProfile o (a*b) (fun s => d s * e s) := by
  refine And.intro (x.1.mul y.1) ?_
  intro s
  simp only [map_mul, Nat.cast_mul]
  exact mul_le_mul' (x.2 s) (y.2 s)

/-- The same complete reader handles every power, including zero. -/
theorem ReaderProfile.pow (x : ReaderProfile o a d) (n : Nat) :
    ReaderProfile o (a ^ n) (fun s => d s ^ n) := by
  refine And.intro (x.1.pow n) ?_
  intro s
  simp only [map_pow, Nat.cast_pow]
  exact pow_le_pow_left' (x.2 s) n

variable {I : Type*} {X : I -> Classes.{u, v, w} S F} {D : I -> S -> Nat}

/-- Combine an arbitrary finite list of profiles, allowing repetitions. -/
theorem readerProfile_word (t : forall i, ReaderProfile o (X i) (D i)) (l : List I) :
    ReaderProfile o (l.map X).prod (fun s => (l.map fun i => D i s).prod) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact readerProfile_one F o
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (t i).mul ih

/-- Every point meets the least of the prescribed widths. -/
theorem ReaderProfile.floor (t : ReaderProfile o a d)
    (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f) :
    Exists fun s => (d s : NNReal) <= f a := by
  have h := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  exact Exists.intro h.choose (t.1.lower _ (fun s => h.choose_spec.2 s (Finset.mem_univ s)) f hf)

/-- Necessary and sufficient joint condition for any family. The
    minimizing site may depend on the complete word. -/
theorem reader_prices_iff (t : forall i, ReaderProfile o (X i) (D i)) (p : I -> NNReal) :
    (Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone f) (forall i, f (X i) <= p i)) <->
      forall l : List I, Exists fun s =>
        ((l.map fun i => D i s).prod : Nat) <= ((l.map p).prod : NNReal) := by
  constructor
  case mp =>
    intro h l
    have le : h.choose (l.map X).prod <= (l.map p).prod := by
      induction l with
      | nil => simp
      | cons i l ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_le_mul' (h.choose_spec.2 i) ih
    have q := (readerProfile_word t l).floor h.choose h.choose_spec.1
    exact Exists.intro q.choose (q.choose_spec.trans le)
  case mpr =>
    intro h
    refine exists_of_site_test (fun l => ?_)
    exact Exists.intro (h l).choose
      (((readerProfile_word t l).2 _).trans (h l).choose_spec)

/-- A direct sufficient certificate in terms of the listed widths. -/
theorem reader_prices_of_weights (t : forall i, ReaderProfile o (X i) (D i))
    (p : I -> NNReal) (k : S -> Nat) (pos : 0 < Finset.univ.sum k)
    (pay : forall i, Finset.univ.prod (fun s => (D i s : NNReal) ^ k s)
      <= p i ^ Finset.univ.sum k) :
    Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone f) (forall i, f (X i) <= p i) := by
  apply exists_site_interpolation k pos
  intro i
  exact (Finset.prod_le_prod (fun s _ => pow_le_pow_left' ((t i).2 s) (k s))).trans (pay i)

/-- Combine profiles using a finite family of natural row multiplicities. -/
theorem readerProfile_prod (t : forall i, ReaderProfile o (X i) (D i))
    (A : Finset I) (m : I -> Nat) :
    ReaderProfile o (A.prod fun i => X i ^ m i) (fun s => A.prod fun i => D i s ^ m i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact readerProfile_one F o
  | insert i A hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((t i).pow (m i)).mul ih

/-- Any fitted budgets must pay for the combined width at some site. -/
theorem reader_prices_necessary (t : forall i, ReaderProfile o (X i) (D i))
    (p : I -> NNReal) (A : Finset I) (m : I -> Nat)
    (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f)
    (fit : forall i, f (X i) <= p i) :
    Exists fun s => (A.prod fun i => D i s ^ m i : Nat) <=
      (A.prod fun i => p i ^ m i : NNReal) := by
  have q := (readerProfile_prod t A m).floor f hf
  refine Exists.intro q.choose (q.choose_spec.trans ?_)
  rw [map_prod]
  exact Finset.prod_le_prod (fun i _ => by rw [map_pow]; exact pow_le_pow_left' (fit i) _)

private theorem reflect_power {x y : NNReal} {n : Nat} (hn : 0 < n)
    (h : x ^ n <= y ^ n) : x <= y := by
  apply le_of_not_gt
  intro lt
  cases n
  case zero => exact Nat.lt_irrefl _ hn
  case succ k =>
    rw [pow_succ, pow_succ] at h
    have g := mul_lt_mul_of_pos_left lt (pow_pos (zero_le.trans_lt lt) k)
    exact g.not_ge (h.trans (mul_le_mul' (pow_le_pow_left' lt.le k) le_rfl))

private theorem scale_step {U B C G : NNReal} {M K : Nat}
    (hm : 0 < M) (hg : 0 < G) (h : U ^ M * G ^ K <= (B ^ M * (C ^ M * G)) ^ K) :
    U <= (C*B) ^ K := by
  apply reflect_power hm
  apply le_of_mul_le_mul_right _ (pow_pos hg K)
  refine h.trans_eq ?_
  rw [show B ^ M * (C ^ M * G) = (C*B) ^ M * G by rw [mul_pow]; ac_rfl,
    mul_pow _ G, <- pow_mul (C*B) M K, Nat.mul_comm M K, pow_mul (C*B)]

/-- Matching integral site weights and row multiplicities give an exact
    optimum. Here L bounds the combined width below at every site, M and K
    are the positive weight totals, and G is the product of base budgets
    counted with row multiplicities. All tests are cross-multiplied.
    Budget ties are allowed and the scale c may be zero. -/
theorem reader_scale_iff (t : forall i, ReaderProfile o (X i) (D i))
    (B : I -> NNReal) (A : Finset I) (m : I -> Nat) (k : S -> Nat) (L : Nat)
    (M K : Nat) (G : NNReal) (hm : A.sum m = M) (hk : Finset.univ.sum k = K)
    (hg : (A.prod fun i => B i ^ m i) = G)
    (pm : 0 < M) (pk : 0 < K) (pg : 0 < G)
    (low : forall s, L <= A.prod fun i => D i s ^ m i)
    (high : forall i, (Finset.univ.prod fun s => (D i s : NNReal) ^ k s) ^ M * G ^ K
        <= (B i ^ M * L) ^ K) (c : NNReal) :
    (Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone f) (forall i, f (X i) <= c * B i)) <->
      (L : NNReal) <= c ^ M * G := by
  constructor
  case mp =>
    intro e
    have q := reader_prices_necessary t (fun i => c * B i) A m e.choose
      e.choose_spec.1 e.choose_spec.2
    have h := (Nat.cast_le.mpr (low q.choose)).trans q.choose_spec
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hm, hg] at h
    exact h
  case mpr =>
    intro ok
    refine reader_prices_of_weights t (fun i => c * B i) k (hk.symm.subst pk) ?_
    intro i
    rw [hk]
    apply scale_step pm pg
    exact (high i).trans (pow_le_pow_left' (mul_le_mul' le_rfl ok) K)

end TensorGeometry.Classes

end
