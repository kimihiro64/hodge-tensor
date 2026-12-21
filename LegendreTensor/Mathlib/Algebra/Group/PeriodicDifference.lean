/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Ring.Periodic

/-!
# Periods of sequences with vanishing forward differences

A sequence in an abelian group with torsion values and a vanishing
iterated forward difference is periodic. No common bound on the
orders of the values is needed.
-/

set_option autoImplicit false

namespace Function

variable {A : Type*} [AddCommGroup A]

/-- A period of the first differences gives a constant increment
for the sequence itself. -/
theorem Periodic.sub_const_of_fwdDiff {f : Nat -> A} {p : Nat}
    (h : Periodic (fwdDiff 1 f) p) (n : Nat) :
    f (n + p) - f n = f p - f 0 := by
  induction n with
  | zero => rw [Nat.zero_add]
  | succ n ih =>
    have eq : f (n + p + 1) - f (n + p) = f (n + 1) - f n := h n
    rw [Nat.succ_add, sub_eq_iff_eq_add.mp eq, sub_eq_add_neg (f (n + 1)),
      add_assoc, add_sub_cancel_left, add_comm, <- sub_eq_add_neg, ih]

/-- Killing that increment gives a period after multiplication. -/
theorem Periodic.of_fwdDiff_nsmul {f : Nat -> A} {p q : Nat}
    (h : Periodic (fwdDiff 1 f) p) (hq : HSMul.hSMul q (f p - f 0) = 0) :
    Periodic f (q * p) := by
  have step (n k : Nat) : f (n + k * p) = HSMul.hSMul k (f p - f 0) + f n := by
    induction k with
    | zero => rw [Nat.zero_mul, Nat.add_zero, zero_smul, zero_add]
    | succ k ih =>
      rw [Nat.succ_mul, <- Nat.add_assoc, sub_eq_iff_eq_add.mp (h.sub_const_of_fwdDiff _),
        ih, succ_nsmul', add_assoc]
  intro n
  rw [step, hq, zero_add]

/-- Polynomial sequences of torsion elements have a positive period.
The group itself can also contain elements of infinite order. -/
theorem exists_periodic_of_torsion_fwdDiff (f : Nat -> A) (d : Nat)
    (hd : (fwdDiff 1)^[d] f = 0)
    (ht : forall i, Exists fun q : Nat => And (0 < q) (HSMul.hSMul q (f i) = 0)) :
    Exists fun p : Nat => And (0 < p) (Periodic f p) := by
  induction d generalizing f with
  | zero =>
    change f = 0 at hd
    rw [hd]
    exact Exists.intro 1 (And.intro (Nat.zero_lt_succ _) (fun _ => rfl))
  | succ d ih =>
    have diff (i j : Nat) :
        Exists fun q : Nat => And (0 < q) (HSMul.hSMul q (f i - f j) = 0) := by
      refine Exists.elim (ht i) (fun a ha => ?_)
      refine Exists.elim (ht j) (fun b hb => ?_)
      refine Exists.intro (a * b) (And.intro (Nat.mul_pos ha.1 hb.1) ?_)
      rw [nsmul_sub, mul_smul, mul_smul, smul_comm a b, ha.2, hb.2, smul_zero,
        smul_zero, sub_self]
    rw [Function.iterate_succ_apply] at hd
    refine Exists.elim (ih (fwdDiff 1 f) hd (fun i => diff (i + 1) i)) (fun p hp => ?_)
    refine Exists.elim (diff p 0) (fun q hq => ?_)
    exact Exists.intro (q * p)
      (And.intro (Nat.mul_pos hq.1 hp.1) (hp.2.of_fwdDiff_nsmul hq.2))

end Function
