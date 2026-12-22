/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FilteredReadings
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Cyclic period labels and the cost of an exact comparison

The observer supplies phases, without any equality test on cycle classes.
The cyclic norm distinguishes the labels. We also charge the width of
a separated linear evaluation across all label and guess pairs.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

private theorem cancel_period (a : Int) (odd : Nat.Coprime 2 a.natAbs) (t : Nat)
    (i j : Fin (2^t)) (h : Dvd.dvd ((2^t:Nat):Int) (((i.val:Int) - (j.val:Int))*a)) :
    i = j := by
  have div := Int.natCast_dvd.mp h
  rw [Int.natAbs_mul] at div
  have d := (odd.pow_left t).dvd_of_dvd_mul_right div
  have zero : (((i.val:Int) - (j.val:Int) : Int) : ZMod (2^t)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr d)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero] at zero
  have vals := congrArg ZMod.val zero
  rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at vals
  exact Fin.ext vals

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- The same integral observer gives a unit at every dyadic depth. -/
theorem odd_period_observer (hp : 0 < p) (v : hodgeClasses Rat X p)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val)) :
    Exists fun n : Nat =>
    Exists fun A : Module.Basis (Sum Unit (Fin n)) Rat (PeriodDomain X p) =>
    Exists fun x : PeriodDomain X p => Exists fun a : Int =>
      integralPeriods X p A v.val /\ Membership.mem (periodLattice X p A) x /\
      liftsEverywhere X p x /\ rationalPeriod X p v.val x = a /\
      Nat.Coprime 2 a.natAbs := by
  refine Exists.elim (unit_period_obstruction X p hp v bad) (fun n hn => ?_)
  refine Exists.elim hn (fun A ha => Exists.intro n (Exists.intro A ?_))
  by_contra miss
  apply ha.2 2 Nat.prime_two
  apply drop_of_observers X p A hp v 2
  intro x hx lift
  refine Exists.elim (ha.1 x hx) (fun a eq => ?_)
  have dvd : Dvd.dvd 2 a.natAbs := by
    by_contra h
    exact miss (Exists.intro x (Exists.intro a
      (And.intro ha.1 (And.intro hx (And.intro lift
        (And.intro eq (Nat.prime_two.coprime_iff_not_dvd.mpr h)))))))
  refine Exists.elim (Int.natCast_dvd.mpr dvd) (fun z hz => Exists.intro z ?_)
  rw [eq, hz, Int.cast_mul, Int.cast_natCast]

/-- Congruence modulo the rational cycle span on the chosen lattice. -/
def cycleMatch (v : hodgeClasses Rat X p) (t : Nat) (i j : Fin (2^t)) : Prop :=
  Exists fun w : algebraicCycleClassSpan X p =>
    periodCongruent X p B (2^t)
      (HSMul.hSMul ((i.val:Rat) - (j.val:Rat)) v.val) w.val

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
theorem cycleMatch_iff (v : hodgeClasses Rat X p)
    (x : PeriodDomain X p) (hx : Membership.mem (periodLattice X p B) x)
    (lift : liftsEverywhere X p x) (a : Int) (eq : rationalPeriod X p v.val x = a)
    (odd : Nat.Coprime 2 a.natAbs) (t : Nat) (i j : Fin (2^t)) :
    cycleMatch X p B v t i j <-> i = j := by
  constructor
  next =>
    intro yes
    refine Exists.elim yes (fun w hw => ?_)
    let u := HSMul.hSMul ((i.val:Rat) - (j.val:Rat)) v.val
    have obs := observers_of_congruent X p B (2^t) u w hw
    refine Exists.elim (obs x hx lift) (fun z hz => ?_)
    unfold u at hz
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hz
    have hz' := (congrArg (fun b : Rat => ((i.val:Rat) - (j.val:Rat)) * b) eq.symm).trans hz
    have h : Dvd.dvd ((2^t:Nat):Int) (((i.val:Int) - (j.val:Int))*a) :=
      Exists.intro z (by exact_mod_cast hz')
    exact cancel_period a odd t i j h
  next =>
    intro e
    subst j
    refine Exists.intro 0 ?_
    intro x _
    refine Exists.intro 0 ?_
    rw [sub_self, zero_smul, Submodule.coe_zero, map_zero, LinearMap.zero_apply, sub_self,
      Int.cast_zero, mul_zero]

/-- The phase is evaluated at the observed integer period. The
numerator agrees with that period on the integral lattice. -/
def periodPhase (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (i j : Fin (2^t)) : Complex :=
  ZMod.stdAddChar (N := 2^t)
    ((((i.val:Int) - (j.val:Int)) * (rationalPeriod X p v.val x).num : Int) : ZMod (2^t))

/-- Normalized cyclic norm of the phase. No equality predicate occurs
in the entries of this matrix. -/
def periodNorm (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) :
    Matrix (Fin (2^t)) (Fin (2^t)) Complex :=
  Matrix.of fun i j =>
    Inv.inv ((2^t:Nat):Complex) *
      (Finset.range (2^t)).sum fun k => periodPhase X p v x t i j ^ k

theorem periodPhase_pow (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (i j : Fin (2^t)) : periodPhase X p v x t i j ^ (2^t) = 1 := by
  rw [periodPhase, <- AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]

/-- The two adjacent maps given by the phase difference and the
normalized norm compose to zero. -/
theorem periodNorm_complex (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (i j : Fin (2^t)) :
    periodNorm X p v x t i j * (periodPhase X p v x t i j - 1) = 0 := by
  rw [periodNorm, Matrix.of_apply, mul_assoc, geom_sum_mul, periodPhase_pow, sub_self, mul_zero]

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1200000 in
theorem periodNorm_identity (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (a : Int) (eq : rationalPeriod X p v.val x = a)
    (odd : Nat.Coprime 2 a.natAbs) (t : Nat) : periodNorm X p v x t = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.one_apply]
  by_cases same : i = j
  next =>
    subst j
    have one : periodPhase X p v x t i i = 1 := by
      rw [periodPhase, sub_self, zero_mul, Int.cast_zero, AddChar.map_zero_eq_one]
    rw [periodNorm, Matrix.of_apply, ite_eq_left rfl]
    simp only [one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    simp
  next =>
    rw [ite_eq_right same]
    have h := periodNorm_complex X p v x t i j
    refine (mul_eq_zero.mp h).resolve_right ?_
    intro zero
    have ph := sub_eq_zero.mp zero
    let b := (rationalPeriod X p v.val x).num
    have hb : b = a := (congrArg Rat.num eq).trans (Rat.num_intCast a)
    have ho : Nat.Coprime 2 b.natAbs :=
      Eq.mpr (congrArg (fun z : Int => Nat.Coprime 2 z.natAbs) hb) odd
    have e : ((((i.val:Int) - (j.val:Int))*b : Int) : ZMod (2^t)) = 0 :=
      ZMod.injective_stdAddChar (ph.trans (ZMod.stdAddChar (N := 2^t)).map_zero_eq_one.symm)
    exact same (cancel_period b ho t i j ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e))

/-- Separating the two arguments of the character gives an actual
linear factorization with one channel per power of the character. -/
theorem periodNorm_factor (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) :
    Exists fun U : Matrix (Fin (2^t)) (Fin (2^t)) Complex =>
    Exists fun V : Matrix (Fin (2^t)) (Fin (2^t)) Complex =>
      U * V = periodNorm X p v x t := by
  have split (i j : Fin (2^t)) : periodPhase X p v x t i j =
      periodPhase X p v x t i 0 * periodPhase X p v x t 0 j := by
    unfold periodPhase
    rw [<- AddChar.map_add_eq_mul, <- Int.cast_add, <- add_mul]
    rw [sub_add_sub_cancel]
  let U : Matrix (Fin (2^t)) (Fin (2^t)) Complex := Matrix.of fun i k =>
    Inv.inv ((2^t:Nat):Complex) * periodPhase X p v x t i 0 ^ k.val
  let V : Matrix (Fin (2^t)) (Fin (2^t)) Complex := Matrix.of fun k j =>
    periodPhase X p v x t 0 j ^ k.val
  refine Exists.intro U (Exists.intro V ?_)
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, periodNorm, Matrix.of_apply, Finset.sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [U, V, Matrix.of_apply]
  rw [split i j, mul_pow, mul_assoc]

/-- The width bound refers to exact separated linear evaluations. -/
def exactPeriodTest (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) : Prop :=
  (forall i j : Fin (2^t), (cycleMatch X p B v t i j <-> i = j) /\
    periodNorm X p v x t i j = if i = j then 1 else 0) /\
  (Exists fun U : Matrix (Fin (2^t)) (Fin (2^t)) Complex =>
    Exists fun V : Matrix (Fin (2^t)) (Fin (2^t)) Complex =>
      U * V = periodNorm X p v x t) /\
  forall (r : Nat) (U : Matrix (Fin (2^t)) (Fin r) Complex)
    (V : Matrix (Fin r) (Fin (2^t)) Complex),
    U * V = periodNorm X p v x t -> 2^t <= r

theorem exactPeriodTest_of_odd (v : hodgeClasses Rat X p)
    (x : PeriodDomain X p) (hx : Membership.mem (periodLattice X p B) x)
    (lift : liftsEverywhere X p x) (a : Int) (eq : rationalPeriod X p v.val x = a)
    (odd : Nat.Coprime 2 a.natAbs) (t : Nat) : exactPeriodTest X p B v x t := by
  have identity := periodNorm_identity X p v x a eq odd t
  refine And.intro ?_ (And.intro (periodNorm_factor X p v x t) ?_)
  next =>
    intro i j
    refine And.intro (cycleMatch_iff X p B v x hx lift a eq odd t i j) ?_
    rw [identity, Matrix.one_apply]
  next =>
    intro r U V h
    have cost := (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width
    rw [h, identity, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at cost
    exact cost

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- A counterexample supplies all dyadic label sizes with one rational
observer. Its cyclic test has a perfect gap, at full separated width. -/
theorem not_hodge_exact_period_tests (failure : Not HodgeConjecture) :
    Exists fun Y : CycleBase =>
    Exists fun integral : IsIntegral Y.left =>
    Exists fun smooth : Smooth Y.hom =>
    Exists fun projective : IsProjective Y.hom =>
    Exists fun q : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      0 < q /\ Exists fun v : hodgeClasses Rat Y q =>
        fullRankReadings Y q v /\
        Exists fun n : Nat =>
        Exists fun A : Module.Basis (Sum Unit (Fin n)) Rat (PeriodDomain Y q) =>
        Exists fun x : PeriodDomain Y q =>
          integralPeriods Y q A v.val /\ Membership.mem (periodLattice Y q A) x /\
          liftsEverywhere Y q x /\ forall t : Nat, exactPeriodTest Y q A v x t := by
  refine Exists.elim (not_hodge_full_rank_readings failure) (fun Y hy => ?_)
  refine Exists.elim hy (fun integral hi => Exists.elim hi (fun smooth hs => ?_))
  refine Exists.elim hs (fun projective hp => Exists.elim hp (fun q hq => ?_))
  refine Exists.intro Y (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro q ?_))))
  refine And.intro hq.1 ?_
  refine Exists.elim hq.2 (fun v hv => Exists.intro v (And.intro hv.2 ?_))
  refine Exists.elim (odd_period_observer Y q hq.1 v hv.1) (fun n hn => ?_)
  refine Exists.elim hn (fun A ha => Exists.elim ha (fun x hx => ?_))
  refine Exists.elim hx (fun a h => ?_)
  refine Exists.intro n (Exists.intro A (Exists.intro x
    (And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 ?_)))))
  exact exactPeriodTest_of_odd Y q A v x h.2.1 h.2.2.1 a h.2.2.2.1 h.2.2.2.2

end
end LegendreTensor.Hodge
