/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Ring

/-!
# A flat smoothing of two transverse components

Under the triangular change u = x + a*z*t and v = w + a*y the equation
x*y = t*(z*w - e) becomes u*y = t*(z*v - e). The closed family u = 0,
z*v = e lies on this hypersurface. After eliminating u its total space
has independent polynomial coordinates with the parameter acting by z*v.
-/

set_option autoImplicit false

namespace MvPolynomial.Node

section Shear

variable {R : Type*} [CommRing R]

/-- The same coordinate change works at all parameter values. -/
theorem change (a x y z w t e : R) :
    x * y - t * (z * w - e) =
      (x + a * z * t) * y - t * (z * (w + a * y) - e) := by
  ring

/-- Substitution for the coordinates eliminated from the closed family. -/
theorem family (a y z v t : R) :
    (-(a * z * t)) * y = t * (z * (v - a * y) - z * v) /\
      z * ((v - a * y) + a * y) = z * v := by
  constructor <;> ring

/-- On the original fibre, multiplying the residual equation by the
appropriate coordinates recovers both presentations of the divisor. -/
theorem residual (a x y z w t : R) (h : x * y = t * (z * w)) :
    (x + a * z * t) * y = t * (z * (w + a * y)) /\
      (x + a * z * t) * w = x * (w + a * y) := by
  constructor
  next =>
    rw [add_mul, h]
    ring
  next =>
    rw [mul_add, mul_left_comm x a, h, add_mul]
    ring

/-- At t = 1 the crossing point has no lift to a nonzero square-zero
parameter with all four coordinates reducing to zero. -/
theorem no_section (e : R) (he : Not (e = 0)) (sq : e * e = 0)
    (x y z w : R) :
    Not ((e * x) * (e * y) = (1 : R) * ((e * z) * (e * w) - e)) := by
  intro h
  rw [mul_mul_mul_comm e x, mul_mul_mul_comm e z, sq, zero_mul, zero_mul,
    one_mul, zero_sub, eq_comm, neg_eq_zero] at h
  exact he h

end Shear

variable {K A : Type*} [Field K]

/-- The ring map giving the family, allowing additional free variables. -/
noncomputable def parameter (i j : A) : RingHom (Polynomial K) (MvPolynomial A K) :=
  (Polynomial.aeval (X i * X j : MvPolynomial A K)).toRingHom

/-- Sending the first variable to the parameter and all others to one
retracts the parameter map. -/
theorem injective (i j : A) (hij : Not (i = j)) :
    Function.Injective (parameter (K := K) i j) := by
  classical
  let s : AlgHom K (MvPolynomial A K) (Polynomial K) :=
    aeval (fun k => if k = i then Polynomial.X else 1)
  have retraction :
      s.comp (Polynomial.aeval (X i * X j : MvPolynomial A K)) =
        AlgHom.id K (Polynomial K) := by
    apply Polynomial.algHom_ext
    simp [s, Ne.symm hij]
  have left (p : Polynomial K) : s (parameter i j p) = p :=
    DFunLike.congr_fun retraction p
  exact Function.LeftInverse.injective (show Function.LeftInverse s
    (parameter (K := K) i j) from left)

/-- Flatness over the entire affine parameter line. -/
theorem flat (i j : A) (hij : Not (i = j)) :
    letI := (parameter (K := K) i j).toAlgebra
    Module.Flat (Polynomial K) (MvPolynomial A K) := by
  let _ := (parameter (K := K) i j).toAlgebra
  have : Module.IsTorsionFree (Polynomial K) (MvPolynomial A K) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r m h
    rw [Algebra.smul_def] at h
    change parameter i j r * m = 0 at h
    exact (mul_eq_zero.mp h).imp_left fun hr =>
      injective i j hij (hr.trans (map_zero _).symm)
  infer_instance

/-- Scheme-theoretic special fibre. Its defining ideal is the
intersection of the two distinct prime coordinate ideals. -/
theorem fibre (i j : A) (hij : Not (i = j)) :
    Ideal.span ({parameter i j Polynomial.X} : Set (MvPolynomial A K)) =
      Min.min (Ideal.span {X i}) (Ideal.span {X j}) := by
  have hp : parameter i j (Polynomial.X : Polynomial K) =
      (X i * X j : MvPolynomial A K) := Polynomial.aeval_X _
  rw [hp]
  ext p
  change _ <-> Membership.mem (Ideal.span {X i} : Ideal (MvPolynomial A K)) p /\
    Membership.mem (Ideal.span {X j} : Ideal (MvPolynomial A K)) p
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  next =>
    intro h
    exact And.intro (dvd_trans (dvd_mul_right _ _) h) (dvd_trans (dvd_mul_left _ _) h)
  next =>
    intro h
    refine h.2.elim fun q hq => ?_
    have hv := h.1
    rw [hq] at hv
    have hq' := (X_prime.dvd_or_dvd hv).resolve_left (fun d => hij (X_dvd_X.mp d))
    rw [hq, mul_comm (X i)]
    exact mul_dvd_mul_left _ hq'

end MvPolynomial.Node
