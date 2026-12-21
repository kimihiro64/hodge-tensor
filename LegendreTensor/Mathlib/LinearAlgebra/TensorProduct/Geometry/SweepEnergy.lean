/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepSigns

/-!
# Energy of a local signed contraction

The second moment identity holds for every incoming tensor, with
any number of other open coordinates. The same relabeling is used
for every output letter, input vector and spectator coordinate.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Sweep

universe u v w

variable {T : Type*} [Fintype T]

/-- Sum of squares on the complete array. -/
def energy (u : T -> Real) : Real := Finset.univ.sum fun i => u i ^ 2

/-- Frobenius norm of a coordinate array. -/
def frob (u : T -> Real) : Real := Real.sqrt (energy u)

theorem energy_nonneg (u : T -> Real) : 0 <= energy u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frob_nonneg (u : T -> Real) : 0 <= frob u := Real.sqrt_nonneg _

theorem frob_sq (u : T -> Real) : frob u ^ 2 = energy u :=
  Real.sq_sqrt (energy_nonneg u)

/-- Subadditivity on one common array. -/
theorem frob_add (u v : T -> Real) : frob (u + v) <= frob u + frob v := by
  apply (Real.sqrt_le_iff).mpr
  refine And.intro (add_nonneg (frob_nonneg _) (frob_nonneg _)) ?_
  have h : (Finset.univ.sum fun i => u i * v i) <= frob u * frob v :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  rw [add_sq, frob_sq, frob_sq]
  simp only [energy, Pi.add_apply, add_sq, Finset.sum_add_distrib, mul_assoc (2 : Real),
    <- Finset.mul_sum]
  linarith

/-- Relabeling the open coordinates preserves the norm. -/
theorem frob_reindex {U : Type*} [Fintype U] (e : Equiv U T) (u : T -> Real) :
    frob (fun i => u (e i)) = frob u := by
  exact congrArg Real.sqrt (Equiv.sum_comp e (fun i => u i ^ 2))

variable {I : Type u} [Fintype I] [DecidableEq I] {A : I -> Type v}
    [forall i, Fintype (A i)] [forall i, DecidableEq (A i)]

/-- One output coordinate with a fixed spectator. -/
def contractRow (r : Relabel A) (f u : Word A -> Real) : Real :=
  Finset.univ.sum fun x => signedRow r f x * u x

/-- The off-diagonal terms vanish in the second moment of the dot product. -/
theorem row_energy (f u : Word A -> Real) :
    (Finset.univ.sum fun r : Relabel A => contractRow r f u ^ 2) =
      (Fintype.card (Relabel A) : Real) *
        (energy f / Fintype.card (Word A)) * energy u := by
  simp only [contractRow, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  have eq (y : Word A) (r : Relabel A) :
      signedRow r f x * u x * (signedRow r f y * u y) =
        signedRow r f x * signedRow r f y * (u x * u y) := by ring
  simp only [eq, <- Finset.sum_mul, signedRow_gram, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), sq (u x)]

variable {O W : Type*} [Fintype O] [Fintype W]

/-- Apply a signed tile to the open input legs. The coordinate in W
collects all untouched registers, including the original input word. -/
def sweep (r : Relabel A) (V : Prod O (Word A) -> Real) (u : Prod W (Word A) -> Real)
    (i : Prod O W) : Real :=
  contractRow r (fun x => V (i.1, x)) (fun x => u (i.2, x))

/-- Squared energy factors exactly when summed over the local choices. -/
theorem sweep_energy (V : Prod O (Word A) -> Real) (u : Prod W (Word A) -> Real) :
    (Finset.univ.sum fun r : Relabel A => energy (sweep r V u)) =
      (Fintype.card (Relabel A) : Real) *
        (energy V / Fintype.card (Word A)) * energy u := by
  unfold energy
  rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sweep, row_energy, energy, div_eq_mul_inv, <- Finset.mul_sum, <- Finset.sum_mul]

omit [forall i, DecidableEq (A i)] in
/-- A deterministic ideal completion at each input has unit mean
square per input, even when output words have multiple preimages. -/
theorem completion_energy [DecidableEq O] (f : Word A -> O) :
    energy (fun i : Prod O (Word A) => if i.1 = f i.2 then 1 else 0) =
      (Fintype.card (Word A) : Real) := by
  unfold energy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [ite_pow]

/-- From a relative energy bound obtain the averaged norm bound
for an arbitrary fixed input. -/
theorem sweep_mean [Nonempty (Word A)] (V : Prod O (Word A) -> Real)
    (u : Prod W (Word A) -> Real) {b : Real} (hb : 0 <= b)
    (cap : energy V <= b ^ 2 * Fintype.card (Word A)) :
    (Finset.univ.sum fun r : Relabel A => frob (sweep r V u)) <=
      (Fintype.card (Relabel A) : Real) * (b * frob u) := by
  have p : 0 < (Fintype.card (Word A) : Real) := by exact_mod_cast Fintype.card_pos
  have h : energy V / Fintype.card (Word A) <= b ^ 2 := by
    apply le_of_mul_le_mul_right _ p
    rwa [div_mul_cancel_of_imp (fun e => (p.ne' e).elim)]
  let m := (Fintype.card (Relabel A) : Real)
  have nm : 0 <= m := Nat.cast_nonneg _
  have s := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Relabel A => (1 : Real)) (fun r => frob (sweep r V u))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, frob_sq, sweep_energy] at s
  have e : (Finset.univ.sum fun r : Relabel A => frob (sweep r V u)) ^ 2 <=
      (m * (b * frob u)) ^ 2 := by
    apply s.trans
    calc
      _ <= m * (m * b ^ 2 * energy u) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h nm) (energy_nonneg _)) nm
      _ = _ := by rw [mul_pow, mul_pow, frob_sq]; ring
  exact le_of_sq_le_sq e (mul_nonneg nm (mul_nonneg hb (frob_nonneg _)))

/-- Removing the small error from an ideal tile preserves a relative
norm bound even if the two remaining components are large separately. -/
theorem remainder_energy (y l : T -> Real) {b : Real}
    (hb : 0 <= b) (cap : energy l <= b ^ 2 * energy y) :
    energy (y - l) <= (1 + b) ^ 2 * energy y := by
  have bound : frob (-l) = frob l := by
    simp [frob, energy]
  have e : frob l <= b * frob y := by
    apply le_of_sq_le_sq _ (mul_nonneg hb (frob_nonneg _))
    rwa [mul_pow, frob_sq, frob_sq]
  have h : frob (y - l) <= (1 + b) * frob y := by
    rw [sub_eq_add_neg, add_mul, one_mul]
    apply (frob_add _ _).trans
    rw [bound]
    exact add_le_add le_rfl e
  have r := mul_self_le_mul_self (frob_nonneg _) h
  rwa [<- sq, <- sq, mul_pow, frob_sq, frob_sq] at r

end TensorGeometry.Sweep

end
