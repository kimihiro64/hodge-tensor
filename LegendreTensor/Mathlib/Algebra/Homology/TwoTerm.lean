/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-!
# Descent equations of a two-term complex

All entries are restricted to a common overlap before multiplication.
The differential f goes from the term with transitions b to the term
with transitions d. A homotopy w goes in the opposite direction.
Matrices g and h present local sections and corrections on pairs.
The two residual identities keep the order of all products, even when
neither system of transitions satisfies the cocycle relation.
-/

set_option autoImplicit false

namespace Matrix.TwoTerm

variable {R n m : Type*} [Ring R] [Fintype n]

/-- Error on pairs for a collection of local generators. -/
def pair (d : Matrix n n R) (gj gi : Matrix n m R)
    (fi : Matrix n n R) (h : Matrix n m R) : Matrix n m R :=
  d * gj + fi * h - gi

/-- Error on triples for the corrections to the generators. -/
def triple (b : Matrix n n R) (hjk hij hik : Matrix n m R)
    (w : Matrix n n R) (gk : Matrix n m R) : Matrix n m R :=
  b * hjk + hij - hik + w * gk

/-- The change of the pair error is determined by the triple error
and the unrepaired defect in the second term. -/
theorem pair_identity (bij dij djk dik fi fj w : Matrix n n R)
    (gi gj gk hij hjk hik : Matrix n m R) (compat : dij * fj = fi * bij) :
    dij * pair djk gk gj fj hjk + pair dij gj gi fi hij - pair dik gk gi fi hik =
      fi * triple bij hjk hij hik w gk + (dij * djk - dik - fi * w) * gk := by
  simp only [pair, triple, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [<- Matrix.mul_assoc dij fj, compat, Matrix.mul_assoc]
  abel

/-- On four charts the next error contains the homotopy equation.
No nilpotence or commutativity of coefficients is required. -/
theorem triple_identity (bij bjk bik dkl fk wijk wijl wikl wjkl : Matrix n n R)
    (gk gl hij hjk hkl hik hjl hil : Matrix n m R)
    (defect : bij * bjk - bik = wijk * fk) :
    bij * triple bjk hkl hjk hjl wjkl gl - triple bik hkl hik hil wikl gl +
      triple bij hjl hij hil wijl gl - triple bij hjk hij hik wijk gk =
      wijk * pair dkl gl gk fk hkl +
        (bij * wjkl - wikl + wijl - wijk * dkl) * gl := by
  simp only [triple, pair, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_assoc]
  rw [<- Matrix.mul_assoc wijk fk, <- defect, Matrix.sub_mul, Matrix.mul_assoc]
  abel

section Split
variable [Fintype m] [DecidableEq n]

/-- A right inverse allows the error on generators to be tested instead
of the full matrix. -/
theorem detect (g : Matrix n m R) (s : Matrix m n R) (hg : g * s = 1)
    (a : Matrix n n R) (h : a * g = 0) : a = 0 := by
  have e := congrArg (fun z => z * s) h
  rwa [Matrix.mul_assoc, hg, Matrix.mul_one, Matrix.zero_mul] at e

/-- If both residuals vanish and the local generators are surjective,
the second transition defect has the prescribed factorization. -/
theorem second_defect (bij dij djk dik fi fj w : Matrix n n R)
    (gi gj gk hij hjk hik : Matrix n m R) (s : Matrix m n R) (hg : gk * s = 1)
    (compat : dij * fj = fi * bij)
    (ij : pair dij gj gi fi hij = 0) (jk : pair djk gk gj fj hjk = 0)
    (ik : pair dik gk gi fi hik = 0) (ijk : triple bij hjk hij hik w gk = 0) :
    dij * djk - dik = fi * w := by
  have e := pair_identity bij dij djk dik fi fj w gi gj gk hij hjk hik compat
  rw [ij, jk, ik, ijk, Matrix.mul_zero, Matrix.mul_zero, add_zero, sub_zero, zero_add] at e
  exact sub_eq_zero.mp (detect gk s hg _ e.symm)

/-- The four-index identity is forced even when f has a kernel. -/
theorem coherence (bij bjk bik dkl fk wijk wijl wikl wjkl : Matrix n n R)
    (gk gl hij hjk hkl hik hjl hil : Matrix n m R) (s : Matrix m n R) (hg : gl * s = 1)
    (defect : bij * bjk - bik = wijk * fk) (kl : pair dkl gl gk fk hkl = 0)
    (jkl : triple bjk hkl hjk hjl wjkl gl = 0)
    (ikl : triple bik hkl hik hil wikl gl = 0)
    (ijl : triple bij hjl hij hil wijl gl = 0)
    (ijk : triple bij hjk hij hik wijk gk = 0) :
    bij * wjkl - wikl + wijl - wijk * dkl = 0 := by
  have e := triple_identity bij bjk bik dkl fk wijk wijl wikl wjkl gk gl
    hij hjk hkl hik hjl hil defect
  simp only [jkl, ikl, ijl, ijk, kl, Matrix.mul_zero, add_zero, zero_add, sub_zero] at e
  exact detect gl s hg _ e.symm

variable [DecidableEq m]

/-- A section of g determines the only possible homotopy. Testing the
relation on all columns of the kernel proves its existence. -/
theorem factor_iff (g : Matrix n m R) (s : Matrix m n R) (hg : g * s = 1)
    (f a : Matrix n n R) (u : Matrix n m R) :
    (forall (x : Matrix m m R) (y : Matrix n m R),
        g * x = f * y -> u * x + a * y = 0) <->
      (exists w : Matrix n n R, a = w * f /\ u + w * g = 0) := by
  constructor
  next =>
    intro h
    have cp := h (1 - s * g) 0 (by
      rw [Matrix.mul_sub, Matrix.mul_one, <- Matrix.mul_assoc, hg, Matrix.one_mul,
        sub_self, Matrix.mul_zero])
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_zero, add_zero] at cp
    have ca := h (s * (f * g)) g (by rw [<- Matrix.mul_assoc, hg, Matrix.one_mul])
    have ea := congrArg (fun z => z * s) ca
    simp only [Matrix.add_mul, Matrix.mul_assoc, hg, Matrix.mul_one, Matrix.zero_mul] at ea
    refine Exists.intro (-(u * s)) (And.intro ?_ ?_)
    next =>
      rw [Matrix.neg_mul, Matrix.mul_assoc]
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ea)
    next =>
      rw [Matrix.neg_mul, Matrix.mul_assoc, <- sub_eq_add_neg]
      exact cp
  next =>
    intro e x y eq
    refine e.elim fun w hw => ?_
    rw [hw.1, eq_neg_of_add_eq_zero_left hw.2, Matrix.neg_mul, Matrix.mul_assoc,
      eq, Matrix.mul_assoc, neg_add_cancel]

omit [DecidableEq n] [DecidableEq m] in
/-- With vanishing pair error, the proposed transition really sends
solutions of the second presentation to solutions of the first. -/
theorem preserve (b d fi fj : Matrix n n R) (gi gj h : Matrix n m R)
    (compat : d * fj = fi * b) (err : pair d gj gi fi h = 0)
    (x : Matrix m m R) (y : Matrix n m R) (hy : gj * x = fj * y) :
    gi * x = fi * (b * y + h * x) := by
  have e : d * gj + fi * h = gi := sub_eq_zero.mp err
  rw [<- e, Matrix.add_mul, Matrix.mul_assoc, hy, <- Matrix.mul_assoc d fj,
    compat, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_add]

/-- Gluing on the kernel is equivalent to a single homotopy for both
the transition defect and the correction. -/
theorem glue_iff (bij bjk bik fk : Matrix n n R)
    (gk hij hjk hik : Matrix n m R) (s : Matrix m n R) (hg : gk * s = 1) :
    (forall (x : Matrix m m R) (y : Matrix n m R), gk * x = fk * y ->
      bij * (bjk * y + hjk * x) + hij * x = bik * y + hik * x) <->
    (exists w : Matrix n n R, bij * bjk - bik = w * fk /\
      triple bij hjk hij hik w gk = 0) := by
  unfold triple
  rw [<- factor_iff gk s hg fk (bij * bjk - bik) (bij * hjk + hij - hik)]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro _
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_add]
  rw [<- sub_eq_zero]
  abel_nf

end Split

end Matrix.TwoTerm
