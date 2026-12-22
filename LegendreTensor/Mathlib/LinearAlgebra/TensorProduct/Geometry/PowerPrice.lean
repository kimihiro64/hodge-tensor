/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.WireExchange
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PlacedComparison

/-!
# Spectral comparison by interpolation at fixed format

At each entry of a placed tensor, read one matrix entry and
multiply by a fixed weight. The entire interpolation identity
survives this operation. A scalar coefficient can be absorbed
at any one site. Taking all powers removes the polynomial cost
of the number of terms without assuming continuity.
-/

set_option autoImplicit false

noncomputable section
namespace TensorGeometry.Classes

private theorem exceeds_polynomial {r : NNReal} (h : 1 < r) (d : Nat) :
    Exists fun n : Nat => ((n + 1 : Nat) : NNReal) ^ d < r ^ n := by
  refine Exists.elim (pow_unbounded_of_one_lt ((2 : NNReal) ^ d) h) fun m hm => ?_
  have two : (0 : NNReal) < 2 ^ d := pow_pos zero_lt_two d
  refine Exists.elim (pow_unbounded_of_one_lt (((m + 1 : Nat) : NNReal) ^ d)
    ((one_lt_div two).mpr hm)) fun k hk => ?_
  have b : m*k + 1 <= (m+1)*2^k := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      (Nat.one_le_pow k 2 (by decide))
  have bc : ((m*k+1 : Nat) : NNReal) <= (((m+1)*2^k : Nat) : NNReal) := Nat.cast_le.mpr b
  refine Exists.intro (m*k) (lt_of_le_of_lt (pow_le_pow_left' bc d) ?_)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, pow_right_comm 2, pow_mul]
  rw [div_pow] at hk
  have a := pow_pos two k
  have e : (r ^ m) ^ k = (r ^ m) ^ k / (2 ^ d) ^ k * (2 ^ d) ^ k :=
    (div_eq_iff a.ne').mp rfl
  exact (mul_lt_mul_of_pos_right hk a).trans_eq e.symm

/-- A polynomial loss with one fixed exponent disappears on taking
all powers. The bound also holds for a zero comparison value. -/
theorem absorb_polynomial {x y : NNReal} (d : Nat)
    (h : forall n : Nat, x ^ n <= ((n + 1 : Nat) : NNReal) ^ d * y ^ n) :
    x <= y := by
  by_cases z : y = 0
  next => simpa only [z, pow_one, mul_zero] using h 1
  have hy : 0 < y := lt_of_le_of_ne bot_le (Ne.symm z)
  apply le_of_not_gt
  intro lt
  refine Exists.elim (exceeds_polynomial ((one_lt_div hy).mpr lt) d) fun n gap => ?_
  rw [div_pow] at gap
  have a := pow_pos hy n
  have e : x ^ n = x ^ n / y ^ n * y ^ n := (div_eq_iff a.ne').mp rfl
  exact (mul_lt_mul_of_pos_right gap a).not_ge (e.ge.trans (h n))

variable {S F : Type} [Fintype S] [Field F] {X : S -> Type} [forall s, Fintype (X s)]

/-- Group the k copies of each site into a single alphabet. -/
def sitePower (T : Tensor F X) (k : Nat) : Tensor F (fun s => Fin k -> X s) :=
  fun x => Finset.univ.prod fun i => T (fun s => x s i)

theorem ofTensor_sitePower (T : Tensor F X) (k : Nat) :
    ofTensor (sitePower T k) = ofTensor T ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    let A : Presentation S F := { alphabet := fun s => Fin 0 -> X s, coeff := sitePower T 0 }
    change ofRep A = ofRep (Presentation.unit S F)
    apply ofEquiv (fun s => Equiv.ofUnique (Fin 0 -> X s) PUnit)
    intro x
    change Finset.univ.prod (fun i : Fin 0 => T (fun s => x s i)) = 1
    exact Finset.prod_of_isEmpty _
  | succ k ih =>
    rw [pow_succ', <- ih]
    let A : Presentation S F := { alphabet := X, coeff := T }
    let B (n : Nat) : Presentation S F :=
      { alphabet := fun s => Fin n -> X s, coeff := sitePower T n }
    change ofRep (B (k+1)) = ofRep (A.prod (B k))
    apply ofEquiv (fun s => (Fin.consEquiv (n := k) (fun _ => X s)).symm)
    intro x
    change Finset.univ.prod (fun i : Fin (k+1) => T (fun s => x s i)) = _
    rw [Fin.prod_univ_succ]
    rfl

/-- A scalar weight is local at any occupied site. -/
theorem ofTensor_weight (o : S) (c : F) (T : Tensor F X) :
    ofTensor (fun x => c * T x) <= ofTensor T := by
  classical
  let f : LocalMap F X X := fun s y x => (if s = o then c else 1) * identity F X s y x
  change Restricts _ _
  refine Exists.intro f ?_
  funext y
  calc
    _ = c * act (identity F X) T y := by
      unfold act
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      unfold kernel f
      rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', mul_assoc]
    _ = _ := by rw [actIdentity]

variable {W : Type} [Fintype W]

/-- Read a matrix through fixed coordinate maps and a fixed mask. -/
def displayEntry (u v : ((s : S) -> X s) -> W) (b : Tensor F X)
    (A : Matrix W W F) : Tensor F X := fun z => b z * A (u z) (v z)

set_option maxHeartbeats 900000 in
-- The interpolation is shared across all dependent site alphabets and all positions.
theorem power_price (f : RingHom (Classes.{0, 0, 0} S F) NNReal) (hf : Monotone f)
    (o : S) (u v : ((s : S) -> X s) -> W) (b : Tensor F X)
    {P : Matrix W W F -> Prop} {M : Matrix W W F} (hw : Matrix.Joint.powerWitness P M)
    {C : NNReal} (upper : forall A, P A -> f (ofTensor (displayEntry u v b A)) <= C) :
    f (ofTensor (displayEntry u v b M)) <= C := by
  classical
  apply absorb_polynomial (Fintype.card W ^ 2)
  intro k
  refine Exists.elim (hw k) fun J hj => Exists.elim hj fun fj hA => ?_
  let _ : Fintype J := fj
  refine Exists.elim hA fun A hc => Exists.elim hc fun c data => ?_
  let D := displayEntry u v b
  let T (j : J) : Tensor F (fun s => Fin k -> X s) :=
    fun z => c j * sitePower (D (A j)) k z
  have eq : sitePower (D M) k = Finset.univ.sum T := by
    funext z
    let x (i : Fin k) := fun s => z s i
    simp only [Finset.sum_apply, T, D, sitePower, displayEntry, Finset.prod_mul_distrib]
    rw [data.2.2 (fun i => u (x i)) (fun i => v (x i)), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _)
  have bound (j : J) : f (ofTensor (T j)) <= C ^ k := by
    refine (hf (ofTensor_weight o (c j) (sitePower (D (A j)) k))).trans ?_
    rw [ofTensor_sitePower, map_pow]
    exact pow_le_pow_left' (upper _ (data.2.1 j)) _
  change f (ofTensor (D M)) ^ k <= _
  rw [<- map_pow, <- ofTensor_sitePower, eq]
  refine (hf (ofTensor_sum_le Finset.univ T)).trans ?_
  rw [map_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => bound j)).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul, <- Nat.cast_pow]
  exact mul_le_mul' (Nat.cast_le.mpr data.1) le_rfl

end TensorGeometry.Classes
end
