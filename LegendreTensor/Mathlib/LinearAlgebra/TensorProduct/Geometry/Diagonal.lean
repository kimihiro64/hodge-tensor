/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Semiring
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Find

/-!
# Full shared labels and tensor rank

Section 3 of OpenAI, Arithmetic tensor geometry (December 11, 2026).
The same symbol is read at every site. Its alphabet size becomes the
natural-number cast in the semiring of mutual restriction classes.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w t

variable {S : Type u} {R : Type w} {J K : Type v} {X : S -> Type v} [CommSemiring R]

open Classical in
/-- The sum of the basis tensors indexed by a single common symbol. -/
def diagonal (S : Type u) (R : Type w) [CommSemiring R] (J : Type v) [Fintype J] :
    Tensor R (fun _ : S => J) :=
  fun y => Finset.univ.sum fun j => if (fun _ : S => j) = y then 1 else 0

/-- A presentation of a full shared label, allowing the empty alphabet. -/
def label (S : Type u) (R : Type w) [CommSemiring R] (J : Type v) [Fintype J] :
    Presentation.{u, v, w} S R where
  alphabet _ := J
  coeff := diagonal S R J

variable [Fintype S] [Fintype J] [Fintype K]

/-- A restriction of the diagonal is a sum of products of columns. -/
theorem actDiagonal (g : LocalMap R (fun _ : S => J) X) (y : (s : S) -> X s) :
    act g (diagonal S R J) y =
      Finset.univ.sum fun j => kernel g y (fun _ => j) := by
  classical
  unfold act diagonal
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_ite]

open Classical in
/-- Relabel a diagonal, keeping all multiplicities of the resulting assignments. -/
theorem pushDiagonal (e : (s : S) -> J -> X s) (y : (s : S) -> X s) :
    push e (diagonal S R J) y =
      Finset.univ.sum fun j => if (fun s => e s j) = y then 1 else 0 := by
  simp only [push, actDiagonal, kernelSend]

namespace Classes

/-- All equicardinal alphabets give the same shared label class. -/
theorem labelEquiv (S : Type u) (R : Type w) [Fintype S] [CommSemiring R] (e : Equiv J K) :
    ofRep (label S R J) = ofRep (label S R K) := by
  apply ofPush (fun _ => e)
  unfold label
  dsimp only
  funext y
  rw [pushDiagonal]
  unfold diagonal
  refine Fintype.sum_equiv e _ _ ?_
  intro j
  by_cases h : (fun _ : S => e j) = y <;> simp [h]

/-- A tag separating two alphabets is present at every site. -/
theorem labelSum (S : Type u) (R : Type w) [Fintype S] [CommSemiring R]
    (J K : Type v) [Fintype J] [Fintype K] :
    ofRep (label S R (Sum J K)) = ofRep (label S R J) + ofRep (label S R K) := by
  rw [ofRep_add]
  apply ofEquiv (A := label S R (Sum J K)) (B := (label S R J).sum (label S R K))
    (fun _ => Equiv.refl _)
  intro x
  change S -> Sum J K at x
  unfold Presentation.sum label
  dsimp only
  rw [direct, Pi.add_apply, pushDiagonal, pushDiagonal]
  unfold diagonal
  rw [Fintype.sum_sum_type]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> split <;> simp_all

/-- The empty alphabet represents the zero class. -/
theorem labelEmpty (S : Type u) (R : Type w) [Fintype S] [CommSemiring R] :
    ofRep (label S R PEmpty.{v+1}) = 0 := by
  change ofRep _ = ofRep (Presentation.empty S R)
  apply ofEquiv (fun _ => Equiv.refl _)
  intro x
  simp [label, diagonal]

/-- A singleton shared label is the unit for grouped tensor product. -/
theorem labelUnit (S : Type u) (R : Type w) [Fintype S] [CommSemiring R] :
    ofRep (label S R PUnit.{v+1}) = 1 := by
  change ofRep _ = ofRep (Presentation.unit S R)
  apply ofEquiv (A := label S R PUnit.{v+1}) (B := Presentation.unit S R)
    (fun _ => Equiv.refl _)
  intro x
  have hx : (fun _ : S => PUnit.unit) = x := Subsingleton.elim _ _
  unfold label Presentation.unit
  dsimp only
  unfold diagonal
  rw [Fintype.sum_unique, ite_eq_left hx]

/-- A full diagonal is exactly the natural-number cast of its alphabet size. -/
theorem labelCard (S : Type u) (R : Type w) [Fintype S] [CommSemiring R]
    (J : Type v) [Fintype J] :
    ofRep (label S R J) = (Fintype.card J : Classes.{u, v, w} S R) := by
  generalize h : Fintype.card J = n
  induction n generalizing J with
  | zero =>
    rw [Nat.cast_zero, <- labelEmpty]
    exact labelEquiv S R (Fintype.equivOfCardEq (by simpa using h))
  | succ n ih =>
    let K := ULift.{v} (Fin n)
    have k : Fintype.card K = n := by simp [K]
    have e : Fintype.card J = Fintype.card (Sum K PUnit.{v+1}) := by
      rw [h, Fintype.card_sum, k, Fintype.card_punit]
    rw [labelEquiv S R (Fintype.equivOfCardEq e), labelSum, ih K k, labelUnit, Nat.cast_succ]

end Classes

variable [forall s, Fintype (X s)]

omit [forall s, Fintype (X s)] in
/-- Each coordinate assignment can be a single rank term. Place its entire
    coefficient at one fixed site and use basis columns at the others. -/
theorem Restricts.ofAssignmentEquiv (o : S) (T : Tensor R X)
    (e : Equiv J ((s : S) -> X s)) : Restricts T (diagonal S R J) := by
  classical
  let f : LocalMap R (fun _ => J) X :=
    fun s y j => (if s = o then T (e j) else 1) * identity R X s y (e j s)
  refine Exists.intro f ?_
  funext y
  rw [actDiagonal]
  let : Fintype ((s : S) -> X s) := Fintype.ofEquiv J e
  calc
    _ = Finset.univ.sum (fun x => kernel (identity R X) y x * T x) := by
      refine Fintype.sum_equiv e _ _ ?_
      intro j
      unfold kernel f
      rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', mul_comm]
    _ = _ := by simp [kernelIdentity]

/-- One invertible entry suffices to produce the scalar unit by local maps. -/
theorem Restricts.unitOfEntry (o : S) {T : Tensor R X} (x : (s : S) -> X s)
    (h : IsUnit (T x)) : Restricts (Presentation.unit S R).coeff T := by
  classical
  let b := h.exists_left_inv.choose
  let f : LocalMap R X (fun _ => PUnit.{v+1}) :=
    fun s _ z => (if s = o then b else 1) * identity R X s (x s) z
  refine Exists.intro f ?_
  funext y
  calc
    _ = b * act (identity R X) T x := by
      unfold act
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      unfold kernel f
      rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', mul_assoc]
    _ = 1 := by
      rw [actIdentity]
      exact h.exists_left_inv.choose_spec
    _ = _ := rfl

namespace Classes

/-- A diagonal factor gives a direct sum of the indicated number of copies. -/
theorem label_mul (J : Type v) [Fintype J] (a : Classes.{u, v, w} S R) :
    ofRep (label S R J) * a = HSMul.hSMul (Fintype.card J) a := by
  rw [labelCard, nsmul_eq_mul]

variable [Nonempty S]

open Classical in
/-- An explicit rank ceiling given by the number of coordinate assignments. -/
theorem ofRep_le_card (A : Presentation.{u, v, w} S R) :
    ofRep A <= (Fintype.card ((s : S) -> A.alphabet s) : Classes.{u, v, w} S R) := by
  let J := ULift.{v} (Fin (Fintype.card ((s : S) -> A.alphabet s)))
  have h : Fintype.card J = Fintype.card ((s : S) -> A.alphabet s) := by simp [J]
  rw [<- h, <- labelCard, ofRep_le]
  exact Restricts.ofAssignmentEquiv (Classical.arbitrary S) A.coeff (Fintype.equivOfCardEq h)

/-- Every tensor class is bounded above by some full shared label. -/
theorem exists_nat_ge (a : Classes.{u, v, w} S R) :
    Exists fun n : Nat => a <= (n : Classes.{u, v, w} S R) := by
  refine induction a ?_
  intro A
  exact Exists.intro _ (ofRep_le_card A)

open Classical in
/-- The least alphabet size giving the tensor by a local restriction. -/
def rank (a : Classes.{u, v, w} S R) : Nat := Nat.find (exists_nat_ge a)

/-- The minimum in the definition of tensor rank is attained. -/
theorem le_rank (a : Classes.{u, v, w} S R) : a <= (rank a : Classes.{u, v, w} S R) := by
  classical
  exact Nat.find_spec (exists_nat_ge a)

/-- Every decomposition gives an upper bound on the rank. -/
theorem rank_le {a : Classes.{u, v, w} S R} {n : Nat}
    (h : a <= (n : Classes.{u, v, w} S R)) : rank a <= n := by
  classical
  exact Nat.find_min' (exists_nat_ge a) h

/-- The empty shared label realizes the zero class. -/
theorem rank_zero : rank (0 : Classes.{u, v, w} S R) = 0 :=
  Nat.eq_zero_of_le_zero (rank_le (by rw [Nat.cast_zero]))

omit [Nonempty S] in
/-- An identically zero array on arbitrary alphabets is in the zero class. -/
theorem ofRep_zero (A : Presentation.{u, v, w} S R) (h : forall x, A.coeff x = 0) :
    ofRep A = 0 := by
  change ofRep _ = ofRep (Presentation.empty S R)
  apply Quotient.sound
  constructor
  case left =>
    refine Exists.intro (fun _ _ _ => 0) ?_
    funext y
    simp [act, Presentation.empty, h]
  case right =>
    refine Exists.intro (fun _ _ _ => 0) ?_
    funext y
    simp [act, h, Presentation.empty]

/-- Over a field any nonzero class can produce the multiplicative unit. -/
theorem one_le_of_ne_zero {F : Type w} [Field F] {a : Classes.{u, v, w} S F}
    (h : Not (a = 0)) : 1 <= a := by
  classical
  revert h
  refine induction a ?_
  intro A h
  have he : Exists fun x => Not (A.coeff x = 0) := by
    apply Classical.byContradiction
    intro hn
    exact h (ofRep_zero A (fun x => Classical.byContradiction fun hz => hn (Exists.intro x hz)))
  exact Restricts.unitOfEntry (Classical.arbitrary S) he.choose
    (isUnit_iff_ne_zero.mpr he.choose_spec)

/-- A decomposition of a tensor also works for every restriction of it. -/
theorem rank_mono : Monotone (rank.{u, v, w} (S := S) (R := R)) :=
  fun _ b h => rank_le (le_trans h (le_rank b))

/-- Rank is subadditive on direct sums. -/
theorem rank_add_le (a b : Classes.{u, v, w} S R) : rank (a + b) <= rank a + rank b := by
  apply rank_le
  rw [Nat.cast_add]
  exact addMono (le_rank a) (le_rank b)

/-- Rank is submultiplicative on grouped products. -/
theorem rank_mul_le (a b : Classes.{u, v, w} S R) : rank (a * b) <= rank a * rank b := by
  apply rank_le
  rw [Nat.cast_mul]
  exact mulMono (le_rank a) (le_rank b)

/-- The class of a coordinate tensor without explicit presentation syntax. -/
def ofTensor (T : Tensor R X) : Classes.{u, v, w} S R :=
  ofRep { alphabet := X, coeff := T }

variable {M : Type t} [Semiring M] [Preorder M]

omit [Nonempty S] [Preorder M] in
/-- Full labels have a prescribed value independent of the spectral point. -/
theorem map_label (f : RingHom (Classes.{u, v, w} S R) M) (J : Type v) [Fintype J] :
    f (ofRep (label S R J)) = (Fintype.card J : M) := by
  rw [labelCard, map_natCast]

omit [Nonempty S] in
/-- An ordinary sum can only decrease the spectral value from the direct sum price. -/
theorem map_add_le (f : RingHom (Classes.{u, v, w} S R) M) (hf : Monotone f)
    (T U : Tensor R X) :
    f (ofTensor (T + U)) <= f (ofTensor T) + f (ofTensor U) := by
  rw [<- map_add]
  apply hf
  exact Restricts.addDirect T U

/-- The upper rank bound uses only monotonicity and preservation of natural numbers. -/
theorem map_le_rank (f : RingHom (Classes.{u, v, w} S R) M) (hf : Monotone f)
    (a : Classes.{u, v, w} S R) : f a <= (rank a : M) := by
  simpa only [map_natCast] using hf (le_rank a)

/-- Pointwise normalization before spectral comparison in Section 3. -/
theorem spectral_bounds {F : Type w} [Field F] (f : RingHom (Classes.{u, v, w} S F) M)
    (hf : Monotone f) {a : Classes.{u, v, w} S F} (h : Not (a = 0)) :
    And (1 <= f a) (f a <= (rank a : M)) := by
  refine And.intro ?_ (map_le_rank f hf a)
  simpa only [map_one] using hf (one_le_of_ne_zero h)

omit [Nonempty S] in
/-- At a single site one column already generates the diagonal of any alphabet. -/
theorem label_le_one_of_unique [Unique S] (J : Type v) [Fintype J] :
    ofRep (label S R J) <= 1 := by
  classical
  change ofRep _ <= ofRep (Presentation.unit S R)
  rw [ofRep_le]
  refine Exists.intro (fun _ _ _ => 1) ?_
  funext y
  change S -> J at y
  have h (j : J) : (fun _ : S => j) = y <-> j = y default := by
    refine Iff.intro (fun he => congrFun he default) ?_
    intro he
    funext s
    rw [Subsingleton.elim s default]
    exact he
  unfold label Presentation.unit
  dsimp only
  simp only [act, kernel, diagonal, h, Fintype.sum_unique, Finset.prod_const_one, one_mul]
  rw [Finset.sum_ite_eq' Finset.univ (y default) (fun _ => (1 : R)),
    ite_eq_left (Finset.mem_univ _)]

omit [Nonempty S] in
/-- A one-site spectrum with natural numbers ordered strictly at one is empty. -/
theorem no_point_of_unique [Unique S] (h : Not ((1 : M) + 1 <= 1))
    (f : RingHom (Classes.{u, v, w} S R) M) : Not (Monotone f) := by
  intro hf
  have k := hf (label_le_one_of_unique (S := S) (R := R) (Sum PUnit.{v+1} PUnit.{v+1}))
  rw [map_label, map_one, Fintype.card_sum, Fintype.card_punit, Nat.cast_add, Nat.cast_one] at k
  exact h k

end Classes

end TensorGeometry

end
