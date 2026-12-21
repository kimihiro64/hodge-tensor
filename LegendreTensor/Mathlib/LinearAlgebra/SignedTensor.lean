/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorPlacements
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Signed endomorphisms on tensor powers

A sign in every earlier factor makes two distinct insertions
anticommute. Within a single factor the prefix cancels. We use
multilinearity only in the first factor where the two orders differ.
-/

set_option autoImplicit false

namespace PiTensorProduct

section

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {n : Nat}

/-- Operators for the signed insertion at i, in tensor order. -/
def signedFactors (S a : Module.End K V) (i j : Fin n) : Module.End K V :=
  if j < i then S else if j = i then a else 1

/-- Apply the factors simultaneously on the actual tensor product. -/
noncomputable def signedMap (S a : Module.End K V) (i : Fin n) :
    Module.End K (PiTensorProduct K (fun _ : Fin n => V)) :=
  map (signedFactors S a i)

/-- An unsigned local operation. -/
noncomputable def singleMap (a : Module.End K V) (i : Fin n) :
    Module.End K (PiTensorProduct K (fun _ : Fin n => V)) :=
  map (Function.update (fun _ : Fin n => (1 : Module.End K V)) i a)

/-- Add at a single differing factor, even for a noninvertible map. -/
theorem map_add_at (f g : Fin n -> Module.End K V) (i : Fin n)
    (same : forall j, Not (j = i) -> f j = g j) :
    map f + map g = map (Function.update f i (f i + g i)) := by
  have eq : Function.update f i (g i) = g :=
    Function.update_eq_iff.mpr (And.intro rfl same)
  rw [PiTensorProduct.map_update_add, Function.update_eq_self, eq]

/-- An endomorphism vanishing in one factor kills the tensor product. -/
theorem map_zero_at (f : Fin n -> Module.End K V) (i : Fin n) (zero : f i = 0) :
    map f = 0 :=
  (mapMultilinear K (fun _ : Fin n => V) (fun _ : Fin n => V)).map_coord_zero
    (m := f) i zero

/-- At the same position both prefix signs cancel. -/
theorem signedMap_mul (S a b : Module.End K V) (ss : S * S = 1) (i : Fin n) :
    signedMap S a i * signedMap S b i = singleMap (a * b) i := by
  unfold signedMap singleMap
  rw [<- PiTensorProduct.map_mul]
  congr 1
  symm
  apply Function.update_eq_iff.mpr
  constructor
  next => simp [signedFactors]
  next =>
    intro j hj
    by_cases lt : j < i <;> simp [signedFactors, lt, hj, ss]

/-- Square zero needs no hypothesis on the other factors. -/
theorem signedMap_square (S a : Module.End K V) (aa : a * a = 0) (i : Fin n) :
    signedMap S a i * signedMap S a i = 0 := by
  unfold signedMap
  rw [<- PiTensorProduct.map_mul]
  apply map_zero_at _ i
  simp [signedFactors, aa]

/-- Exactly the earlier of two factors contributes a minus sign. -/
theorem signedMap_exchange (S a b : Module.End K V) (sa : S * a = -(a * S))
    {i j : Fin n} (lt : i < j) :
    signedMap S a i * signedMap S b j + signedMap S b j * signedMap S a i = 0 := by
  unfold signedMap
  rw [<- PiTensorProduct.map_mul, <- PiTensorProduct.map_mul]
  refine (map_add_at _ _ i ?_).trans (map_zero_at _ i ?_)
  next =>
    intro k hk
    by_cases h : k < i
    next => simp [signedFactors, h, lt_trans h lt]
    next => simp [signedFactors, h, hk]
  next => simp [signedFactors, lt, sa]

/-- The sign may come from either factor, depending on their order. -/
theorem signedMap_anti (S a b : Module.End K V) (sa : S * a = -(a * S))
    (sb : S * b = -(b * S)) (i j : Fin n) (ne : Not (i = j)) :
    signedMap S a i * signedMap S b j + signedMap S b j * signedMap S a i = 0 := by
  cases lt_or_gt_of_ne ne with
  | inl lt => exact signedMap_exchange S a b sa lt
  | inr gt =>
    rw [add_comm]
    exact signedMap_exchange S b a sb gt

/-- The same-slot anticommutator is the unsigned local operation. -/
theorem signedMap_pair (S a b : Module.End K V) (ss : S * S = 1) (i : Fin n) :
    signedMap S a i * signedMap S b i + signedMap S b i * signedMap S a i =
      singleMap (a * b + b * a) i := by
  rw [signedMap_mul S a b ss, signedMap_mul S b a ss]
  exact (PiTensorProduct.map_update_add _ i _ _).symm

/-- Project each marked slot with P and each other slot with 1-P. -/
noncomputable def patternMap (P : Module.End K V) (s : Finset (Fin n)) :
    Module.End K (PiTensorProduct K (fun _ : Fin n => V)) :=
  map (fun i => if Membership.mem s i then P else 1 - P)

/-- In every pattern the one-site projector has eigenvalue zero or one. -/
theorem patternMap_single (P : Module.End K V) (pp : P * P = P)
    (s : Finset (Fin n)) (i : Fin n) :
    patternMap P s * singleMap P i =
      if Membership.mem s i then patternMap P s else 0 := by
  unfold patternMap singleMap
  rw [<- PiTensorProduct.map_mul]
  by_cases hi : Membership.mem s i
  next =>
    rw [ite_eq_left hi]
    congr 1
    funext j
    by_cases h : j = i
    next =>
      subst j
      simp [hi, pp]
    next => simp [Function.update_of_ne h]
  next =>
    rw [ite_eq_right hi]
    apply map_zero_at _ i
    simp [hi, sub_mul, pp]

/-- All binary patterns together separate tensors. No basis or
finite-dimensionality is needed, even at tensor length zero. -/
theorem patternMap_joint (P : Module.End K V)
    (v : PiTensorProduct K (fun _ : Fin n => V))
    (kill : forall s : Finset (Fin n), patternMap P s v = 0) : v = 0 := by
  let f (t s : Finset (Fin n)) (i : Fin n) : Module.End K V :=
    if Membership.mem t i then 1 else if Membership.mem s i then P else 1 - P
  have all (t : Finset (Fin n)) : forall s : Finset (Fin n), map (f t s) v = 0 := by
    induction t using Finset.induction_on with
    | empty =>
      intro s
      simpa only [f, patternMap, Finset.notMem_empty, ite_false] using kill s
    | @insert i t hi ih =>
      intro s
      let a := f t (insert i s)
      let b := f t (s.erase i)
      have eq (j : Fin n) (ne : Not (j = i)) : a j = b j := by
        simp [a, b, f, ne]
      have split : Function.update a i (a i + b i) = f (insert i t) s := by
        apply Function.update_eq_iff.mpr
        constructor
        next => simp [a, b, f, hi, add_sub_cancel]
        next =>
          intro j ne
          simp [a, f, ne]
      rw [<- split, <- map_add_at a b i eq, LinearMap.add_apply]
      exact (congrArg (fun z => z + map b v) (ih (insert i s))).trans
        ((zero_add _).trans (ih (s.erase i)))
  have top : f Finset.univ Finset.univ = fun _ => (1 : Module.End K V) := by
    funext i
    simp [f]
  have hv := all Finset.univ Finset.univ
  rw [top, PiTensorProduct.map_one] at hv
  exact hv

end

section Bound

open Module TensorInsertion

variable {K V W : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] {n : Nat}

/-- Restrict to a space embedded in the tensor power. The only rank
loss is the image after projecting every factor away from the two
active directions. No coordinates on the embedded space are supplied. -/
theorem signedMap_bound (A : Submodule K W)
    (pair : LinearMap (RingHom.id K) W (Module.Dual K W))
    (sep : Function.Injective pair)
    (S d q : Module.End K V) (ss : S * S = 1)
    (dd : d * d = 0) (qq : q * q = 0) (sd : S * d = -(d * S)) (sq : S * q = -(q * S))
    (pp : (d * q + q * d) * (d * q + q * d) = d * q + q * d)
    (D Q : Fin n -> Module.End K W)
    (e : LinearMap (RingHom.id K) W (PiTensorProduct K (fun _ : Fin n => V)))
    (inj : Function.Injective e)
    (de : forall i x, e (D i x) = signedMap S d i (e x))
    (qe : forall i x, e (Q i x) = signedMap S q i (e x))
    (kill : forall i (a b : A), pair (D i a) b = 0)
    (branch : (forall i (a : A), Membership.mem A (D i a)) \/
      (forall i (a b : A), pair (Q i a) b = 0)) :
    2 * pairingRank A pair <= finrank K W +
      finrank K (LinearMap.range ((patternMap (d * q + q * d) Bot.bot).comp e)) := by
  let P := d * q + q * d
  let T := PiTensorProduct K (fun _ : Fin n => V)
  let empty := (patternMap P (Bot.bot : Finset (Fin n))).comp e
  let coord := (Module.finBasis K (LinearMap.range empty)).equivFun
  let idle := coord.toLinearMap.comp empty.rangeRestrict
  let J := Prod (Subtype (fun s : Finset (Fin n) => s.Nonempty)) (Module.Dual K T)
  let read : J -> Module.Dual K W :=
    fun j => j.2.comp ((patternMap P j.1.val).comp e)
  have zero (a : Module.End K V) (F : Fin n -> Module.End K W) (aa : a * a = 0)
      (fe : forall i x, e (F i x) = signedMap S a i (e x)) (i : Fin n) :
      F i * F i = 0 := by
    apply LinearMap.ext
    intro x
    apply inj
    rw [Module.End.mul_apply, fe, fe, <- Module.End.mul_apply, signedMap_square S a aa]
    simp
  have anti (a b : Module.End K V) (F G : Fin n -> Module.End K W)
      (sa : S * a = -(a * S)) (sb : S * b = -(b * S))
      (fe : forall i x, e (F i x) = signedMap S a i (e x))
      (ge : forall i x, e (G i x) = signedMap S b i (e x))
      (i j : Fin n) (ne : Not (i = j)) : F i * G j + G j * F i = 0 := by
    apply LinearMap.ext
    intro x
    apply inj
    rw [LinearMap.add_apply, map_add, Module.End.mul_apply, Module.End.mul_apply,
      fe, ge, ge, fe, <- Module.End.mul_apply, <- Module.End.mul_apply,
      <- LinearMap.add_apply, signedMap_anti S a b sa sb i j ne]
    simp
  refine signed_bound A pair sep D Q kill branch (zero d D dd de) (zero q Q qq qe)
    (anti d d D D sd sd de de) (anti q q Q Q sq sq qe qe) (anti d q D Q sd sq de qe)
    _ idle read (fun j => j.1.val) (fun j => j.1.property) ?_ ?_
  next =>
    intro v hv h
    apply inj
    rw [map_zero]
    apply patternMap_joint P
    intro s
    by_cases hs : s.Nonempty
    next =>
      by_contra bad
      have out : Not (Membership.mem (Bot.bot : Submodule K T) (patternMap P s (e v))) :=
        fun mem => bad ((Submodule.mem_bot K).mp mem)
      refine Exists.elim (Submodule.exists_le_ker_of_notMem out) (fun f hf => ?_)
      exact hf.1 (h (Prod.mk (Subtype.mk s hs) f))
    next =>
      rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      have z : empty.rangeRestrict v = 0 := coord.map_eq_zero_iff.mp hv
      exact congrArg Subtype.val z
  next =>
    intro i j v
    have transfer : e ((D i * Q i + Q i * D i) v) = singleMap P i (e v) := by
      rw [LinearMap.add_apply, map_add, Module.End.mul_apply, Module.End.mul_apply,
        de, qe, qe, de, <- Module.End.mul_apply, <- Module.End.mul_apply,
        <- LinearMap.add_apply, signedMap_pair S d q ss]
    simp only [read, LinearMap.comp_apply, transfer, <- Module.End.mul_apply,
      patternMap_single P pp]
    split <;> simp

end Bound

end PiTensorProduct
