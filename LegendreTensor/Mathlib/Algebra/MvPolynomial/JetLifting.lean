/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Ring

/-!
# Detecting a nonvertical prime from a finite jet

The exact test is saturation by the parameter. On a Noetherian chart
one exponent controls all centers. For polynomial equations a single
scaled differential test also suffices, with a sharp precision loss.
Only residuals satisfying the polynomial relations need correction.
-/

set_option autoImplicit false

namespace Ideal

variable {A : Type*} [CommRing A]

/-- A prime through the prescribed center avoiding c exists exactly
when the saturation of the equations by c lies in the center. -/
theorem exists_prime_le_avoiding_iff (I Q : Ideal A) [Q.IsPrime] (c : A) :
    (exists P : Ideal A, P.IsPrime /\ I <= P /\ P <= Q /\ Not (Membership.mem P c)) <->
    forall (n : Nat) (g : A), Membership.mem I (c ^ n * g) -> Membership.mem Q g := by
  constructor
  case mp =>
    rintro h n g hg
    have hp := h.choose_spec
    apply hp.2.2.1
    exact (hp.1.mem_or_mem (hp.2.1 hg)).resolve_left
      (fun hpow => hp.2.2.2 (hp.1.mem_of_pow_mem n hpow))
  case mpr =>
    intro h
    let S := max (Submonoid.powers c) Q.primeCompl
    have hd : Disjoint (I : Set A) (S : Set A) := by
      apply Set.disjoint_left.mpr
      intro f hf hs
      let a := (Submonoid.mem_sup.mp hs).choose
      have ha := (Submonoid.mem_sup.mp hs).choose_spec
      let b := ha.2.choose
      have hb := ha.2.choose_spec
      let n := ((Submonoid.mem_powers_iff a c).mp ha.1).choose
      have hn := ((Submonoid.mem_powers_iff a c).mp ha.1).choose_spec
      exact (mem_primeCompl_iff.mp hb.1) (h n b (by rwa [hn, hb.2]))
    let P := (I.exists_le_prime_disjoint S hd).choose
    have hp := (I.exists_le_prime_disjoint S hd).choose_spec
    refine Exists.intro P (And.intro hp.1 (And.intro hp.2.1 (And.intro ?_ ?_)))
    next =>
      intro g hg
      by_contra hq
      exact Set.disjoint_left.mp hp.2.2 hg
        (Submonoid.mem_sup_right (mem_primeCompl_iff.mpr hq))
    next =>
      exact Set.disjoint_right.mp hp.2.2 (Submonoid.mem_sup_left (Submonoid.mem_powers c))

/-- The same saturation exponent works at every center on one chart. -/
theorem exists_saturation_exponent [IsNoetherianRing A] (I : Ideal A) (c : A) :
    exists d : Nat, forall (n : Nat) (g : A), Membership.mem I (c ^ n * g) ->
      Membership.mem I (c ^ d * g) := by
  let J : OrderHom Nat (Submodule A A) := {
    toFun := fun n => Submodule.comap (LinearMap.mulLeft A (c ^ n)) I
    monotone' := by
      intro n m h g hg
      change Membership.mem I (c ^ n * g) at hg
      change Membership.mem I (c ^ m * g)
      rw [<- Nat.sub_add_cancel h, pow_add, mul_assoc]
      exact I.mul_mem_left _ hg
  }
  have h := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A) J
  let d := h.choose
  refine Exists.intro d ?_
  intro n g hg
  change Membership.mem (J d) g
  rw [h.choose_spec (max d n) (le_max_left d n)]
  exact J.monotone (le_max_right d n) hg

/-- One equality of consecutive colon ideals suffices for stabilization. -/
theorem saturation_of_step (I : Ideal A) (c : A) (d : Nat)
    (step : forall g, Membership.mem I (c ^ (d + 1) * g) ->
      Membership.mem I (c ^ d * g)) :
    forall (n : Nat) (g : A), Membership.mem I (c ^ n * g) ->
      Membership.mem I (c ^ d * g) := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero, one_mul] at hg
    exact I.mul_mem_left _ hg
  | succ n ih =>
    intro g hg
    apply step
    rw [pow_succ, mul_assoc]
    rw [pow_succ, mul_assoc] at hg
    exact ih (c * g) hg

/-- A jet to order d + 1 over a prime element forces a prime
specializing to its center if the c-torsion is killed by c^d. -/
theorem exists_prime_of_jet {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal A) (c : A) (d : Nat)
    (step : forall g, Membership.mem I (c ^ (d + 1) * g) ->
      Membership.mem I (c ^ d * g))
    (f : RingHom A R) (hc : Prime (f c))
    (jet : forall z, Membership.mem I z -> Dvd.dvd (f c ^ (d + 1)) (f z)) :
    exists P : Ideal A, P.IsPrime /\ I <= P /\
      P <= Ideal.comap f (Ideal.span {f c}) /\ Not (Membership.mem P c) := by
  let primeSpan : (Ideal.span {f c}).IsPrime := (Ideal.span_singleton_prime hc.ne_zero).mpr hc
  apply (exists_prime_le_avoiding_iff I _ c).mpr
  intro n g hg
  have hm := jet _ (saturation_of_step I c d step n g hg)
  rw [map_mul, map_pow, pow_succ] at hm
  exact mem_comap.mpr (mem_span_singleton.mpr
    ((mul_dvd_mul_iff_left (pow_ne_zero d hc.ne_zero)).mp hm))

end Ideal

namespace MvPolynomial

variable {R i j : Type*} [CommRing R] [Fintype i]

/-- Directional derivative at x, linear in the perturbation w. -/
noncomputable def evalDifferential (x w : i -> R) (f : MvPolynomial i R) : R :=
  Finset.univ.sum fun k => eval x (pderiv k f) * w k

private theorem differential_mul_X (x w : i -> R) (f : MvPolynomial i R) (k : i) :
    evalDifferential x w (f * X k) =
      evalDifferential x w f * x k + eval x f * w k := by
  classical
  have e (u : i) : eval x (pderiv u (X k)) =
      if k = u then (1 : R) else 0 := by
    rw [pderiv_X, Pi.single_apply]
    split <;> simp
  simp only [evalDifferential, pderiv_mul, map_add, map_mul, eval_X, e, add_mul,
    mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Both perturbations may be arbitrary. The derivative stays at the
original point, also when adding a second correction at a finer scale. -/
theorem eval_two_steps (x v w : i -> R) (a b : R) (f : MvPolynomial i R) :
    (exists m : R, eval (fun k => x k + a * v k) f = eval x f + a * m) /\
    (exists q : R, eval (fun k => x k + a * v k + a * b * w k) f =
      eval (fun k => x k + a * v k) f +
        a * b * evalDifferential x w f + a * b * a * q) := by
  induction f using induction_on with
  | C r =>
    constructor
    next => exact Exists.intro 0 (by simp)
    next => exact Exists.intro 0 (by simp [evalDifferential])
  | add f g hf hg =>
    have he : evalDifferential x w (f + g) =
        evalDifferential x w f + evalDifferential x w g := by
      simp only [evalDifferential, map_add, add_mul, Finset.sum_add_distrib]
    constructor
    next =>
      refine hf.1.elim fun m hm => hg.1.elim fun n hn => Exists.intro (m + n) ?_
      rw [map_add, map_add, hm, hn]
      ring
    next =>
      refine hf.2.elim fun m hm => hg.2.elim fun n hn => Exists.intro (m + n) ?_
      rw [map_add, map_add, hm, hn, he]
      ring
  | mul_X f k hf =>
    refine hf.1.elim fun m hm => hf.2.elim fun q hq => ?_
    let d := evalDifferential x w f
    constructor
    next =>
      refine Exists.intro (m * (x k + a * v k) + eval x f * v k) ?_
      rw [map_mul, map_mul, eval_X, eval_X, hm]
      ring
    next =>
      refine Exists.intro (q * (x k + a * v k) + d * v k + m * w k +
        b * d * w k + a * b * q * w k) ?_
      rw [map_mul, map_mul, eval_X, eval_X, hq, hm, differential_mul_X]
      dsimp only [d]
      ring

private theorem lift_residuals (F : j -> MvPolynomial i R) (x : i -> R)
    (h t : R) (jet : forall l, Dvd.dvd (h * (h * t)) (eval x (F l)))
    (solve : forall (n : Nat) (v : i -> R) (u : j -> R),
      (forall l, eval (fun k => x k + h * t * v k) (F l) = h * (h * t) * t ^ n * u l) ->
      exists w : i -> R, forall l,
      Dvd.dvd (h * t) (evalDifferential x w (F l) + h * u l)) (n : Nat) :
    exists v : i -> R, forall l, Dvd.dvd (h * (h * t) * t ^ n)
      (eval (fun k => x k + h * t * v k) (F l)) := by
  induction n with
  | zero =>
    refine Exists.intro (fun _ => 0) ?_
    simpa using jet
  | succ n ih =>
    refine ih.elim fun v hv => ?_
    let u := fun l => (hv l).choose
    refine (solve n v u (fun l => (hv l).choose_spec)).elim fun w hw => ?_
    refine Exists.intro (fun k => v k + t ^ n * w k) ?_
    intro l
    refine (hw l).elim fun s hs => ?_
    refine (eval_two_steps x v w (h * t) (t ^ n) (F l)).2.elim fun q hq => ?_
    have hu : eval (fun k => x k + h * t * v k) (F l) =
        h * (h * t) * t ^ n * u l := (hv l).choose_spec
    have hd := eq_sub_of_add_eq hs
    refine Exists.intro (s + q) ?_
    have he : (fun k => x k + h * t * (v k + t ^ n * w k)) =
        fun k => x k + h * t * v k + h * t * t ^ n * w k := by
      funext k
      ring
    rw [he, hq, hu, hd, pow_succ]
    ring

private theorem prime_of_jets [IsDomain R] (F : j -> MvPolynomial i R)
    (x : i -> R) (h t : R) (ht : Prime t)
    (jets : forall n : Nat, exists v : i -> R, forall l, Dvd.dvd (h * (h * t) * t ^ n)
      (eval (fun k => x k + h * t * v k) (F l))) :
    exists P : Ideal (MvPolynomial i R), P.IsPrime /\
      Ideal.span (Set.range F) <= P /\
      P <= Ideal.comap (eval x) (Ideal.span {t}) /\ Not (Membership.mem P (C t)) := by
  let primeSpan : (Ideal.span {t}).IsPrime := (Ideal.span_singleton_prime ht.ne_zero).mpr ht
  apply (Ideal.exists_prime_le_avoiding_iff _ _ (C t)).mpr
  intro n g hg
  refine (jets n).elim fun v hv => ?_
  let y := fun k => x k + h * t * v k
  have hI : Ideal.span (Set.range F) <=
      Ideal.comap (eval y) (Ideal.span {t ^ (n + 1)}) := by
    apply Ideal.span_le.mpr
    intro f hf
    refine hf.elim fun l hl => ?_
    rw [<- hl]
    apply Ideal.mem_comap.mpr
    apply Ideal.mem_span_singleton.mpr
    apply dvd_trans _ (hv l)
    exact Exists.intro (h * h) (by rw [pow_succ]; ring)
  have hm := Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp (hI hg))
  rw [map_mul, map_pow, eval_C, pow_succ] at hm
  have hy := (mul_dvd_mul_iff_left (pow_ne_zero n ht.ne_zero)).mp hm
  apply Ideal.mem_comap.mpr
  apply Ideal.mem_span_singleton.mpr
  refine (eval_two_steps x v v (h * t) 1 g).1.elim fun m hm => ?_
  change eval y g = _ at hm
  rw [hm] at hy
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left t h) m)).mp hy

/-- One approximate solution gives jets of arbitrarily high order.
The right inverse of the differential is needed only up to a scalar
h and modulo h*t. It is tested once, at the original point. -/
theorem exists_jets_of_differential (F : j -> MvPolynomial i R) (x : i -> R)
    (h t : R) (jet : forall l, Dvd.dvd (h * (h * t)) (eval x (F l)))
    (solve : forall u : j -> R, exists w : i -> R, forall l,
      Dvd.dvd (h * t) (evalDifferential x w (F l) + h * u l)) (n : Nat) :
    exists v : i -> R, forall l, Dvd.dvd (h * (h * t) * t ^ n)
      (eval (fun k => x k + h * t * v k) (F l)) := by
  exact lift_residuals F x h t jet (fun _ _ u _ => solve u) n

/-- In a domain a good jet forces a nonvertical prime through its
reduction. There is no completeness or Noetherian hypothesis. -/
theorem exists_prime_of_differential [IsDomain R] (F : j -> MvPolynomial i R)
    (x : i -> R) (h t : R) (ht : Prime t)
    (jet : forall l, Dvd.dvd (h * (h * t)) (eval x (F l)))
    (solve : forall u : j -> R, exists w : i -> R, forall l,
      Dvd.dvd (h * t) (evalDifferential x w (F l) + h * u l)) :
    exists P : Ideal (MvPolynomial i R), P.IsPrime /\
      Ideal.span (Set.range F) <= P /\
      P <= Ideal.comap (eval x) (Ideal.span {t}) /\ Not (Membership.mem P (C t)) := by
  exact prime_of_jets F x h t ht (exists_jets_of_differential F x h t jet solve)

/-- For a syzygy between equations every normalized residual satisfies
the same linear relation modulo the displacement of the point. -/
theorem dvd_relation_of_residual [IsDomain R] [Fintype j]
    (F S : j -> MvPolynomial i R)
    (rel : (Finset.univ.sum fun l => S l * F l) = 0)
    (x v : i -> R) (a b : R) (hb : Not (b = 0)) (u : j -> R)
    (res : forall l, eval (fun k => x k + a * v k) (F l) = b * u l) :
    Dvd.dvd a (Finset.univ.sum fun l => eval x (S l) * u l) := by
  let y := fun k => x k + a * v k
  have hz : (Finset.univ.sum fun l => eval y (S l) * u l) = 0 := by
    apply Or.resolve_left _ hb
    apply mul_eq_zero.mp
    rw [Finset.mul_sum, <- map_zero (eval y), <- rel, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul, show eval y (F l) = b * u l from res l]
    ring
  rw [<- sub_zero (Finset.univ.sum fun l => eval x (S l) * u l), <- hz,
    <- Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro l _
  refine (eval_two_steps x v v a 1 (S l)).1.elim fun m hm => ?_
  change eval y (S l) = _ at hm
  rw [hm]
  exact Exists.intro (-m * u l) (by ring)

/-- It suffices to correct residuals satisfying the polynomial
relations among the equations, reduced at the initial point.
Any subset of the relations can be used by ignoring the others. -/
theorem exists_prime_of_relations [IsDomain R] [Fintype j]
    (F : j -> MvPolynomial i R) (x : i -> R) (h t : R) (hh : Not (h = 0)) (ht : Prime t)
    (jet : forall l, Dvd.dvd (h * (h * t)) (eval x (F l)))
    (solve : forall u : j -> R,
      (forall S : j -> MvPolynomial i R, (Finset.univ.sum fun l => S l * F l) = 0 ->
        Dvd.dvd (h * t) (Finset.univ.sum fun l => eval x (S l) * u l)) ->
      exists w : i -> R, forall l,
        Dvd.dvd (h * t) (evalDifferential x w (F l) + h * u l)) :
    exists P : Ideal (MvPolynomial i R), P.IsPrime /\
      Ideal.span (Set.range F) <= P /\
      P <= Ideal.comap (eval x) (Ideal.span {t}) /\ Not (Membership.mem P (C t)) := by
  apply prime_of_jets F x h t ht
  apply lift_residuals F x h t jet
  intro n v u hu
  apply solve u
  intro S hs
  have nz := mul_ne_zero (mul_ne_zero hh (mul_ne_zero hh ht.ne_zero))
    (pow_ne_zero n ht.ne_zero)
  exact dvd_relation_of_residual F S hs x v (h * t) _ nz u hu

/-- Any direction corrected by the scaled differential satisfies the
linearized syzygies modulo t. A relation with a unit coefficient hence
precludes a right inverse on all directions. -/
theorem dvd_relation_of_correction [IsDomain R] [Fintype j]
    (F S : j -> MvPolynomial i R)
    (rel : (Finset.univ.sum fun l => S l * F l) = 0)
    (x w : i -> R) (h t : R) (hh : Not (h = 0))
    (jet : forall l, Dvd.dvd (h * t) (eval x (F l)))
    (u : j -> R) (corr : forall l,
      Dvd.dvd (h * t) (evalDifferential x w (F l) + h * u l)) :
    Dvd.dvd t (Finset.univ.sum fun l => eval x (S l) * u l) := by
  have pd (k : i) : Dvd.dvd (h * t) (Finset.univ.sum fun l =>
      eval x (S l) * eval x (pderiv k (F l))) := by
    have eq := congrArg (eval x) (congrArg (pderiv k) rel)
    simp only [map_sum, pderiv_mul, map_zero, map_add, map_mul,
      Finset.sum_add_distrib] at eq
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq)]
    apply dvd_neg.mpr
    exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (jet l) _
  have hd : Dvd.dvd (h * t) (Finset.univ.sum fun l =>
      eval x (S l) * evalDifferential x w (F l)) := by
    simp only [evalDifferential, Finset.mul_sum, <- mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.dvd_sum
    intro k _
    rw [<- Finset.sum_mul]
    exact dvd_mul_of_dvd_left (pd k) _
  have hc : Dvd.dvd (h * t) (Finset.univ.sum fun l =>
      eval x (S l) * (evalDifferential x w (F l) + h * u l)) :=
    Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (corr l) _
  simp only [mul_add, Finset.sum_add_distrib] at hc
  apply (mul_dvd_mul_iff_left hh).mp
  rw [Finset.mul_sum]
  have he : (Finset.univ.sum fun l => h * (eval x (S l) * u l)) =
      Finset.univ.sum fun l => eval x (S l) * (h * u l) :=
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  exact (dvd_add_right hd).mp hc

/-- Full correction requires every relation to vanish at the center. -/
theorem dvd_relation_coeff_of_full_correction [IsDomain R] [Fintype j]
    (F S : j -> MvPolynomial i R)
    (rel : (Finset.univ.sum fun l => S l * F l) = 0)
    (x : i -> R) (h t : R) (hh : Not (h = 0))
    (jet : forall l, Dvd.dvd (h * t) (eval x (F l)))
    (solve : forall u : j -> R, exists w : i -> R, forall l,
      Dvd.dvd (h * t) (evalDifferential x w (F l) + h * u l)) (k : j) :
    Dvd.dvd t (eval x (S k)) := by
  classical
  let u : j -> R := fun l => if l = k then 1 else 0
  refine (solve u).elim fun w hw => ?_
  have hc := dvd_relation_of_correction F S rel x w h t hh jet u hw
  simpa only [u, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using hc

/-- Sharpness even for two equations. The jet has precision t^(2*e)
and its differential is exactly t^e times the identity. Nevertheless
all primes containing the equations also contain the parameter. -/
theorem vertical_jet_at_double_order (t : R) (e : Nat) :
    exists F : Bool -> MvPolynomial Bool R,
      (forall k, eval (fun _ => 0) (F k) = t ^ (2 * e)) /\
      (forall (w : Bool -> R) k,
        evalDifferential (fun _ => 0) w (F k) = t ^ e * w k) /\
      forall P : Ideal (MvPolynomial Bool R), P.IsPrime ->
        Ideal.span (Set.range F) <= P -> Membership.mem P (C t) := by
  let h : MvPolynomial Bool R := C (t ^ e)
  let F : Bool -> MvPolynomial Bool R := fun k =>
    h * X k + (if k then 0 else X false * X true) + h * h
  refine Exists.intro F (And.intro ?_ (And.intro ?_ ?_))
  next =>
    intro k
    cases k <;> simp [F, h, two_mul, pow_add]
  next =>
    intro w k
    cases k <;> simp [F, h, evalDifferential, pderiv_X, Pi.single_apply]
  next =>
    intro P hp hP
    have mem (k : Bool) : Membership.mem P (F k) :=
      hP (Ideal.subset_span (Set.mem_range_self k))
    have rel : h ^ 3 = h * F false - X false * F true := by
      simp only [F, Bool.false_eq_true, ite_false, ite_true]
      ring
    apply hp.mem_of_pow_mem e
    rw [<- map_pow]
    apply hp.mem_of_pow_mem 3
    rw [rel]
    exact P.sub_mem (P.mul_mem_left _ (mem false)) (P.mul_mem_left _ (mem true))

end MvPolynomial
