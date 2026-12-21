/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.MvPolynomial.JetLifting
import Mathlib.Algebra.BigOperators.Fin

/-!
# Coupled correction of the five Plucker quadrics

On the chart p12 = 1 keep p13, p14, p15, p23, p24, p25 fixed.
Three adjustable entries p34, p35, p45 suffice for all five equations.
The two polynomial identities exclude an unrestricted right inverse.
-/

set_option autoImplicit false
noncomputable section

namespace MvPolynomial

variable {R i : Type*} [CommRing R]

/-- The five Plucker quadrics on a two-plane in five coordinates.
The entries are supplied in lexicographic order. -/
def pluckerFive {A : Type*} [CommRing A] (a b c d e f g u v w : A) : Fin 5 -> A :=
  ![a*u - b*f + c*e, a*v - b*g + d*e, a*w - c*g + d*f,
    b*w - c*v + d*u, e*w - f*v + g*u]

private theorem first_relation {A : Type*} [CommRing A] (a b c d e f g u v w : A) :
    (Finset.univ.sum fun l => ![-d, c, -b, a, (0 : A)] l *
      pluckerFive a b c d e f g u v w l) = 0 := by
  simp [Fin.sum_univ_five, pluckerFive]
  ring

private theorem second_relation {A : Type*} [CommRing A] (a b c d e f g u v w : A) :
    (Finset.univ.sum fun l => ![-g, f, -e, (0 : A), a] l *
      pluckerFive a b c d e f g u v w l) = 0 := by
  simp [Fin.sum_univ_five, pluckerFive]
  ring

/-- This obstruction persists under every polynomial parametrization
that keeps the first Plucker coordinate nonzero at the center. -/
theorem pluckerFive_no_full_correction [IsDomain R] [Fintype i]
    (a b c d e f g u v w : MvPolynomial i R) (x : i -> R)
    (h t : R) (hh : Not (h = 0)) (pivot : Not (Dvd.dvd t (eval x a)))
    (jet : forall l, Dvd.dvd (h * t) (eval x (pluckerFive a b c d e f g u v w l))) :
    Not (forall z : Fin 5 -> R, exists y : i -> R, forall l,
      Dvd.dvd (h * t)
        (evalDifferential x y (pluckerFive a b c d e f g u v w l) + h * z l)) := by
  intro solve
  apply pivot
  exact dvd_relation_coeff_of_full_correction _ ![-d, c, -b, a, 0]
    (first_relation a b c d e f g u v w) x h t hh jet solve 3

/-- The normalized chart with three unknown entries. -/
def pluckerChart (b c d e f g : R) : Fin 5 -> MvPolynomial (Fin 3) R :=
  pluckerFive 1 (C b) (C c) (C d) (C e) (C f) (C g) (X 0) (X 1) (X 2)

/-- A residual satisfying both identities can be corrected without
losing any precision. No division by a polynomial is required. -/
theorem pluckerChart_correction (b c d e f g : R) (x : Fin 3 -> R) (t : R)
    (z : Fin 5 -> R)
    (r : Dvd.dvd t (-d * z 0 + c * z 1 + -b * z 2 + z 3))
    (s : Dvd.dvd t (-g * z 0 + f * z 1 + -e * z 2 + z 4)) :
    exists y : Fin 3 -> R, forall l,
      Dvd.dvd t (evalDifferential x y (pluckerChart b c d e f g l) + z l) := by
  refine Exists.intro ![-z 0, -z 1, -z 2] ?_
  simp [Fin.forall_fin_succ, evalDifferential, Fin.sum_univ_three,
    pluckerChart, pluckerFive, pderiv_X]
  simpa using And.intro r s

/-- Specialize the jet criterion to all five equations at once.
The prime lies over the full ideal even though the unrestricted
test fails by the first relation. -/
theorem pluckerChart_prime [IsDomain R] (b c d e f g : R)
    (x : Fin 3 -> R) (t : R) (ht : Prime t)
    (jet : forall l, Dvd.dvd t (eval x (pluckerChart b c d e f g l))) :
    exists P : Ideal (MvPolynomial (Fin 3) R), P.IsPrime /\
      Ideal.span (Set.range (pluckerChart b c d e f g)) <= P /\
      P <= Ideal.comap (eval x) (Ideal.span {t}) /\ Not (Membership.mem P (C t)) := by
  apply exists_prime_of_relations _ x 1 t one_ne_zero ht
  next => simpa using jet
  intro z hz
  have r := hz ![-C d, C c, -C b, 1, 0]
    (first_relation 1 (C b) (C c) (C d) (C e) (C f) (C g) (X 0) (X 1) (X 2))
  have s := hz ![-C g, C f, -C e, 0, 1]
    (second_relation 1 (C b) (C c) (C d) (C e) (C f) (C g) (X 0) (X 1) (X 2))
  simp only [one_mul]
  apply pluckerChart_correction
  next => simpa [Fin.sum_univ_five] using r
  next => simpa [Fin.sum_univ_five] using s

end MvPolynomial
