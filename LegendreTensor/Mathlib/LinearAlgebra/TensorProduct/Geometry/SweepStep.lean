/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepEnergy

/-!
# A single signed relabeling for the entire branch family

Choose a relabeling after bounding the sum of weighted norms over
all the current branches. Both terms of a split use this same choice.
The local deterministic estimate can be iterated without assuming
independence of errors across branches.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Sweep

universe u v w

variable {J T : Type*} [Fintype J] [Fintype T]

/-- Sum the branch tensors entry by entry. -/
def merge (u : J -> T -> Real) (x : T) : Real := Finset.univ.sum fun j => u j x

/-- Weight each branch norm by a power of its correction count. -/
def potential (q : Real) (d : J -> Nat) (u : J -> T -> Real) : Real :=
  Finset.univ.sum fun j => q ^ d j * frob (u j)

/-- A branch family expands the ideal tensor and meets a joint norm budget. -/
def Paid (q : Real) (d : J -> Nat) (u : J -> T -> Real) (y : T -> Real) (b : Real) : Prop :=
  And (merge u = y) (potential q d u <= b)

/-- The initial array is a single branch with no corrections. -/
theorem paid_start (q : Real) (y : T -> Real) :
    Paid q (fun _ : Unit => 0) (fun _ => y) y (frob y) := by
  refine And.intro ?_ (by simp [potential])
  funext i
  simp [merge]

/-- A change of coordinates for the open state does not spend norm. -/
theorem Paid.reindex {q b : Real} {d : J -> Nat} {u : J -> T -> Real} {y : T -> Real}
    (h : Paid q d u y b) {U : Type*} [Fintype U] (e : Equiv U T) :
    Paid q d (fun j i => u j (e i)) (fun i => y (e i)) b := by
  refine And.intro (funext fun i => congrFun h.1 (e i)) ?_
  simpa only [potential, frob_reindex] using h.2

variable {I : Type u} [Fintype I] [DecidableEq I] {A : I -> Type v}
    [forall i, Fintype (A i)] [forall i, DecidableEq (A i)]

variable {W O : Type*} [Fintype W] [Fintype O]

omit [forall i, DecidableEq (A i)] [Fintype W] [Fintype O] in
/-- The same local map commutes with merging the incoming branches. -/
theorem sweep_merge (r : Relabel A) (V : Prod O (Word A) -> Real)
    (u : J -> Prod W (Word A) -> Real) :
    merge (fun j => sweep r V (u j)) = sweep r V (merge u) := by
  funext i
  simp only [merge, sweep, contractRow, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [forall i, DecidableEq (A i)] [Fintype W] [Fintype O] in
/-- The two terms reconstruct the signed ideal tile before any norm estimate. -/
theorem sweep_split (r : Relabel A) (Y L : Prod O (Word A) -> Real)
    (u : Prod W (Word A) -> Real) :
    sweep r L u + sweep r (Y - L) u = sweep r Y u := by
  funext i
  simp only [Pi.add_apply, sweep, contractRow, signedRow, Pi.sub_apply, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Increase the count only in the correction branch. -/
def bump (d : J -> Nat) (j : Prod J Bool) : Nat :=
  if j.2 then d j.1 + 1 else d j.1

/-- Apply the two local choices, keeping all main terms together. -/
def branch (r : Relabel A) (Y L : Prod O (Word A) -> Real)
    (u : J -> Prod W (Word A) -> Real) (j : Prod J Bool) : Prod O W -> Real :=
  if j.2 then sweep r L (u j.1) else sweep r (Y - L) (u j.1)

omit [forall i, DecidableEq (A i)] [Fintype W] [Fintype O] in
/-- The full branch state has exactly the desired sum. -/
theorem branch_merge (r : Relabel A) (Y L : Prod O (Word A) -> Real)
    (u : J -> Prod W (Word A) -> Real) :
    merge (branch r Y L u) = sweep r Y (merge u) := by
  rw [<- sweep_merge]
  funext i
  simp only [merge, Fintype.sum_prod_type, Fintype.sum_bool, branch, ite_true,
    Bool.false_eq_true, ite_false]
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (sweep_split r Y L (u j)) i

variable [Nonempty (Word A)] {q b e : Real} {d : J -> Nat}
    {u : J -> Prod W (Word A) -> Real} {y : Prod W (Word A) -> Real}

/-- The weighted sum of branch norms obeys the same mean bound as
one tensor. No independence between branches is required. -/
theorem potential_mean (V : Prod O (Word A) -> Real) (u : J -> Prod W (Word A) -> Real)
    (d : J -> Nat) (hq : 0 <= q) (hb : 0 <= b)
    (cap : energy V <= b ^ 2 * Fintype.card (Word A)) :
    (Finset.univ.sum fun r : Relabel A => potential q d (fun j => sweep r V (u j))) <=
      (Fintype.card (Relabel A) : Real) * (b * potential q d u) := by
  unfold potential
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [<- Finset.mul_sum, mul_left_comm b (q ^ d j),
    mul_left_comm (Fintype.card (Relabel A) : Real) (q ^ d j)]
  exact mul_le_mul_of_nonneg_left (sweep_mean V (u j) hb cap) (pow_nonneg hq _)

omit [Nonempty (Word A)] [forall i, DecidableEq (A i)] in
/-- The correction contributes one additional factor of q. -/
theorem branch_potential (r : Relabel A) (Y L : Prod O (Word A) -> Real)
    (u : J -> Prod W (Word A) -> Real) (d : J -> Nat) (q : Real) :
    potential q (bump d) (branch r Y L u) =
      q * potential q d (fun j => sweep r L (u j)) +
        potential q d (fun j => sweep r (Y - L) (u j)) := by
  unfold potential
  rw [Fintype.sum_prod_type, Finset.mul_sum, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [bump, branch, pow_succ, mul_left_comm, mul_assoc]

omit [forall i, DecidableEq (A i)] in
/-- A completion or check step with no split leaves the budget unchanged. -/
theorem exists_check (hq : 0 <= q) (paid : Paid q d u y b)
    (V : Prod O (Word A) -> Real) (cap : energy V <= Fintype.card (Word A)) :
    Exists fun r : Relabel A =>
      Paid q d (fun j => sweep r V (u j)) (sweep r V y) b := by
  classical
  have h := potential_mean V u d hq (zero_le_one : (0 : Real) <= 1)
    (by simpa only [one_pow, one_mul] using cap)
  rw [one_mul] at h
  have s := Finset.exists_le_of_sum_le (f := fun r : Relabel A =>
    potential q d (fun j => sweep r V (u j))) (g := fun _ => potential q d u)
    Finset.univ_nonempty (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h)
  exact Exists.intro s.choose (And.intro (by rw [sweep_merge, paid.1])
    (s.choose_spec.2.trans paid.2))

omit [forall i, DecidableEq (A i)] in
/-- Choose a single relabeling for the whole expanded family with the
tilted cost factor, while preserving the ideal signed contraction. -/
theorem exists_step (hq : 0 <= q) (he : 0 <= e) (paid : Paid q d u y b)
    (Y L : Prod O (Word A) -> Real) (ideal : energy Y = Fintype.card (Word A))
    (small : energy L <= e ^ 2 * energy Y) :
    Exists fun r : Relabel A => Paid q (bump d) (branch r Y L u) (sweep r Y y)
      ((q * e + (1 + e)) * b) := by
  classical
  have rest := remainder_energy Y L he small
  rw [ideal] at small rest
  have hl := potential_mean L u d hq he small
  have hm := potential_mean (Y - L) u d hq (add_nonneg zero_le_one he) rest
  let m := q * e + (1 + e)
  have pos : 0 <= m := add_nonneg (mul_nonneg hq he) (add_nonneg zero_le_one he)
  have avg : (Finset.univ.sum fun r : Relabel A => potential q (bump d) (branch r Y L u)) <=
      Finset.univ.sum fun _ : Relabel A => m * potential q d u := by
    simp only [branch_potential, Finset.sum_add_distrib, <- Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left hl hq) hm).trans
    unfold m
    exact le_of_eq (by ring)
  have s := Finset.exists_le_of_sum_le Finset.univ_nonempty avg
  exact Exists.intro s.choose (And.intro (by rw [branch_merge, paid.1])
    (s.choose_spec.2.trans (mul_le_mul_of_nonneg_left paid.2 pos)))

end TensorGeometry.Sweep

end
