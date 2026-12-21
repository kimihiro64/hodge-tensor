/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.ClearedReadout
import PeriodFrame

/-!
# Tensor powers of an unnormalized pair of geometric samples

Both columns are taken directly from the finite family. Only the error
is measured after applying the inverse, and its denominator is charged
once per tensor factor in each surviving column.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : hodgeClasses Rat X p) (Z : Closeds (productSpace X X).left)
    (u w : ProductTest X p Z)

/-- Inverse coefficients in the order false, true. The zero convention
for singular pairs is Lean's ordinary division by zero. -/
def sampleInverse (i j : Bool) : Rat :=
  (if i then
    if j then projectedBit X p v Z u false else -projectedBit X p v Z u true
   else
    if j then -projectedBit X p v Z w false else projectedBit X p v Z w true) /
    pairMinor X p v Z u w

def samplePower (m : Nat) : Matrix (PeriodWord m) (PeriodWord m) Real :=
  periodPower X p v (m := m) (fun _ _ => Z) (fun i j => if j i then w else u)

def sampleReadout (m : Nat) : Matrix (PeriodWord m) (PeriodWord m) Real :=
  Matrix.of fun i j =>
    Finset.univ.prod fun t : Fin m => (sampleInverse X p v Z u w (i t) (j t) : Real)

set_option maxHeartbeats 1400000 in
private theorem single_decode (nz : Not (pairMinor X p v Z u w = 0)) (r j : Bool) :
    (Finset.univ.sum fun i : Bool =>
      (projectedBit X p v Z (if i then w else u) r : Real) *
      (sampleInverse X p v Z u w i j : Real)) = if r = j then 1 else 0 := by
  have eq : (Finset.univ.sum fun i : Bool =>
      projectedBit X p v Z (if i then w else u) r * sampleInverse X p v Z u w i j) =
        if r = j then 1 else 0 := by
    rw [Fintype.sum_bool]
    unfold sampleInverse
    rw [<- mul_div_assoc, <- mul_div_assoc, <- add_div, div_eq_iff nz]
    cases r <;> cases j <;> simp [pairMinor] <;> ring
  simpa only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : Rat -> Real),
    Rat.cast_one, Rat.cast_zero] using congrArg (Rat.cast : Rat -> Real) eq

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3800 in
/-- The two original samples work at every length. All mixed words of
the inverse product are included in the matrix multiplication. -/
theorem sample_decode (nz : Not (pairMinor X p v Z u w = 0)) (m : Nat) :
    samplePower X p v Z u w m * sampleReadout X p v Z u w m = 1 := by
  apply Matrix.ext
  intro r j
  let f (t : Fin m) (b : Bool) :=
    (projectedBit X p v Z (if b then w else u) (r t) : Real) *
    (sampleInverse X p v Z u w b (j t) : Real)
  have eq : (Finset.univ.sum fun i : PeriodWord m =>
      samplePower X p v Z u w m r i * sampleReadout X p v Z u w m i j) =
      Finset.univ.prod (fun t => Finset.univ.sum (f t)) := by
    rw [Fintype.prod_sum f]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    rw [Finset.prod_mul_distrib]
    rfl
  rw [Matrix.mul_apply, eq, Matrix.one_apply]
  have entry (t : Fin m) : Finset.univ.sum (f t) = if r t = j t then 1 else 0 :=
    single_decode X p v Z u w nz (r t) (j t)
  by_cases same : r = j
  next =>
    rw [ite_eq_left same]
    apply Finset.prod_eq_one
    intro t _
    rw [entry, ite_eq_left (congrFun same t)]
  next =>
    rw [ite_eq_right same]
    have diff : Exists fun t => Not (r t = j t) := by
      by_contra! h
      exact same (funext h)
    refine Exists.elim diff (fun t ht => ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    rw [entry, ite_eq_right ht]

/-- D is a common denominator of the four entries, before powering. -/
def clearsSample (D : Nat) : Prop :=
  0 < D /\ forall i j, Exists fun a : Int =>
    (D : Rat) * sampleInverse X p v Z u w i j = a

theorem exists_sample_denominator :
    Exists fun D : Nat => clearsSample X p v Z u w D := by
  let d (t : Prod Bool Bool) := (sampleInverse X p v Z u w t.1 t.2).den
  let D := Finset.univ.prod d
  refine Exists.intro D (And.intro (Finset.prod_pos (fun t _ => Rat.den_pos _)) ?_)
  intro i j
  let z := sampleInverse X p v Z u w i j
  have dvd : Dvd.dvd z.den D := Finset.dvd_prod_of_mem d (Finset.mem_univ (Prod.mk i j))
  refine Exists.elim dvd (fun k hk => ?_)
  refine Exists.intro (z.num * (k : Int)) ?_
  change (D:Rat) * z = _
  rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]

theorem sample_clear_power {D : Nat} (hd : clearsSample X p v Z u w D) (m : Nat)
    (i j : PeriodWord m) :
    Exists fun z : Int => ((D^m:Nat):Real) * sampleReadout X p v Z u w m i j = z := by
  let a (t : Fin m) := (hd.2 (i t) (j t)).choose
  have eq (t : Fin m) :
      (D:Real) * (sampleInverse X p v Z u w (i t) (j t) : Real) = (a t:Real) := by
    exact_mod_cast (show (D:Rat) * sampleInverse X p v Z u w (i t) (j t) = a t from
      (hd.2 (i t) (j t)).choose_spec)
  refine Exists.intro (Finset.univ.prod a) ?_
  have result := Finset.prod_congr (show (Finset.univ : Finset (Fin m)) = Finset.univ from rfl)
    (fun t _ => eq t)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at result
  rw [Int.cast_prod, Nat.cast_pow]
  exact result

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3800 in
/-- Apply the rank estimate to the original sample matrix. The rank of A
is charged before decoding. The correction keeps its original modulus. -/
theorem sample_cost (nz : Not (pairMinor X p v Z u w = 0))
    (m : Nat) (A G : Matrix (PeriodWord m) (PeriodWord m) Real)
    {a d D R : Nat} {e : Real} (ha : 0 < a) (hd : 0 < d)
    (hD : clearsSample X p v Z u w D)
    (den : forall i j, Exists fun z : Int => (a:Real) * A i j = z)
    (high : forall i j, Exists fun z : Int => G i j = (d:Real) * z)
    (hr : A.rank <= R) (he : 0 <= e)
    (err : ((samplePower X p v Z u w m - (A + G)) *
      sampleReadout X p v Z u w m).frobeniusSq <= e^2 * (2:Real)^m) :
    Exists fun t : Nat =>
      t <= 2^m /\ (1-e^2) * (2:Real)^m <= (t:Real) /\
      (d:Real)^t * 2^(2^m - t) <=
        ((a:Real) * d)^R * (D:Real)^(m*t) * (1+e)^(2^m) := by
  have card : Fintype.card (PeriodWord m) = 2^m := by simp [PeriodWord]
  have size : (Fintype.card (PeriodWord m):Real) = (2:Real)^m := by simp [PeriodWord]
  rw [<- size] at err
  have result := Matrix.two_error_readout _ A G _ (sample_decode X p v Z u w nz m)
    ha hd (pow_pos hD.1 m) den high (sample_clear_power X p v Z u w hD m) hr he err
  refine Exists.elim result (fun t ht => Exists.intro t ?_)
  rw [size, card, Nat.cast_pow, <- pow_mul (D:Real)] at ht
  exact ht

end
end LegendreTensor.Hodge
