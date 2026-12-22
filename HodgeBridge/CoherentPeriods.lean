/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import BoundaryPeriods
import LocalReadings

/-!
# The simultaneous arithmetic cost on coherent periods

Test a rational class on the first open against one chosen homology
lift. Require the correcting class to vanish after a further exclusion.
The second open can depend on the correction. A single ambient observer
controls all these choices along any prescribed increasing sequence of supports.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

/-- Simultaneous accuracy on an identity block after allowing a different
local reading in every position, including the off-diagonal positions. -/
def patchSaving (x : PeriodDomain X p) : Prop :=
  Exists fun n : Nat => 0 < n /\
  Exists fun C : Matrix (Fin n) (Fin n) Rat =>
  Exists fun Z : Matrix (Fin n) (Fin n) Real =>
  Exists fun G : Matrix (Fin n) (Fin n) Real =>
  Exists fun base : Nat => Exists fun b : Nat => Exists fun q : Nat =>
  Exists fun e : Real =>
    (forall i j, localReading X p x (C i j)) /\
    2 <= base /\ 1 <= q /\ 0 <= e /\ e < 1 /\
    (forall i j, Exists fun z : Int => (base : Real)^b * Z i j = z) /\
    (forall i j, Exists fun z : Int => G i j = (base : Real)^q * z) /\
    (1 - (C.map (fun r => (r : Real)) + (Z + G))).frobeniusSq <= e^2 * n /\
    ((b : Real) + q) * Z.rank * Real.log base <
      n * ((q * Real.log base - Real.log 2) * (1-e^2) + Real.log 2 - Real.log (1+e))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3600 in
/-- The exact arithmetic threshold detects whether the observer
has an answer on a cycle. This includes arbitrary choices of supports,
local classes and lifts in each entry. -/
theorem patchSaving_iff (x : PeriodDomain X p) :
    patchSaving X p x <-> Not (liftsEverywhere X p x) := by
  constructor
  next =>
    intro save lift
    refine Exists.elim save fun n hn => Exists.elim hn.2 fun C hc =>
      Exists.elim hc fun Z hz => Exists.elim hz fun G hg =>
      Exists.elim hg fun base hbase => Exists.elim hbase fun b hb =>
      Exists.elim hb fun q hq => Exists.elim hq fun e h => ?_
    have zero : C.map (fun r => (r : Real)) = 0 := by
      apply Matrix.ext
      intro i j
      refine Exists.elim ((localReading_iff X p x _).mp (h.1 i j)) fun w hw => ?_
      have eq := (algebraic_iff_lift_tests X p w.val).mp w.property x lift
      simp only [Matrix.map_apply, <- hw, eq, Rat.cast_zero, Matrix.zero_apply]
    have err := h.2.2.2.2.2.2.2.1
    rw [zero, zero_add] at err
    have bound := Matrix.two_error_rank_log Z G h.2.1 h.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 le_rfl h.2.2.2.1 (by rw [Fintype.card_fin]; exact err)
    rw [Fintype.card_fin] at bound
    exact (not_lt_of_ge bound) h.2.2.2.2.2.2.2.2
  next =>
    intro fail
    have someCycle : Exists fun w : algebraicCycleClassSpan X p =>
        Not (rationalPeriod X p w.val x = 0) := by
      by_contra! no
      apply fail
      intro z hz
      apply (componentPeriod_zero_iff X p z hz x).mp
      exact cycle_period_zero X p x no z hz
    refine Exists.elim someCycle fun w hw => ?_
    let a := Inv.inv (rationalPeriod X p w.val x)
    have one : localReading X p x 1 := by
      apply (localReading_iff X p x 1).mpr
      refine Exists.intro (HSMul.hSMul a w) ?_
      change rationalPeriod X p (HSMul.hSMul a w.val) x = 1
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact (isUnit_iff_ne_zero.mpr hw).inv_mul_cancel
    refine Exists.intro 1 (And.intro (by decide) (Exists.intro 1 (Exists.intro 0
      (Exists.intro 0 (Exists.intro 2 (Exists.intro 0 (Exists.intro 1 (Exists.intro 0 ?_))))))))
    refine And.intro (fun i j => ?_) (And.intro (by decide) (And.intro (by decide)
      (And.intro le_rfl (And.intro zero_lt_one ?_))))
    next => rw [Subsingleton.elim i j, Matrix.one_apply_eq]; exact one
    refine And.intro (fun _ _ => Exists.intro 0 (by simp))
      (And.intro (fun _ _ => Exists.intro 0 (by simp)) (And.intro ?_ ?_))
    next =>
      have same : (1 : Matrix (Fin 1) (Fin 1) Rat).map (fun r => (r : Real)) = 1 := by
        ext i j
        rw [Subsingleton.elim i j, Matrix.map_apply, Matrix.one_apply_eq,
          Matrix.one_apply_eq, Rat.cast_one]
      rw [same]
      simp [Matrix.frobeniusSq]
    next =>
      simp only [Matrix.rank_zero, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, one_mul]
      simpa only [Nat.cast_one, one_mul] using
        Matrix.two_error_log_coefficient_pos (base := 2) (q := 1)
          (by decide) (by decide) (e := 0) le_rfl zero_lt_one

/-- With no local contribution the identity itself attains the
arithmetic threshold at base two, q = 1 and zero real error. -/
theorem patch_equality (x : PeriodDomain X p) (n : Nat) :
    let C := (0 : Matrix (Fin n) (Fin n) Rat)
    let Z := (1 : Matrix (Fin n) (Fin n) Real)
    let G := (0 : Matrix (Fin n) (Fin n) Real)
    (forall i j, localReading X p x (C i j)) /\
    (forall i j, Exists fun z : Int => (2 : Real)^0 * Z i j = z) /\
    (forall i j, Exists fun z : Int => G i j = (2 : Real)^1 * z) /\
    (1 - (C.map (fun r => (r : Real)) + (Z + G))).frobeniusSq = 0 /\
    ((0 : Real) + 1) * Z.rank * Real.log 2 =
      n * ((1 * Real.log 2 - Real.log 2) * (1-(0 : Real)^2) + Real.log 2 - Real.log (1+0)) := by
  intro C Z G
  have rem : C.map (fun r => (r : Real)) = 0 := by ext; simp [C]
  refine And.intro (fun i j => ?_) (And.intro (fun i j => ?_)
    (And.intro (fun i j => Exists.intro 0 (by simp [G])) (And.intro ?_ ?_)))
  next =>
    apply (localReading_iff X p x _).mpr
    exact Exists.intro 0 (by simp [C])
  next =>
    refine Exists.intro (if i = j then 1 else 0) ?_
    by_cases h : i = j <;> simp [Z, h]
  next => rw [rem]; simp [Z, G, Matrix.frobeniusSq]
  next => simp [Z, Matrix.rank_one]

variable {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- The support pair, representative and comparison size may depend
on the observer. Only observers with a period outside twice the integers
need to be handled. -/
def repairOdd (v : hodgeClasses Rat X p) : Prop :=
  forall x, Membership.mem (periodLattice X p B) x ->
    Not (Exists fun z : Int => rationalPeriod X p v.val x = (2 : Rat) * z) ->
      patchSaving X p x

theorem drop_iff_repair [Fintype I] (hp : 0 < p) (v : hodgeClasses Rat X p)
    (hv : integralPeriods X p B v.val) :
    modularDrop X p B v 2 <-> repairOdd X p B v := by
  constructor
  next =>
    intro drop x hx odd
    apply (patchSaving_iff X p x).mpr
    intro lift
    apply odd
    simpa only [Nat.cast_ofNat] using
      observers_of_drop X p B hp v hv Nat.prime_two drop x hx lift
  next =>
    intro repair
    apply drop_of_observers X p B hp v 2
    intro x hx lift
    by_contra no
    apply (patchSaving_iff X p x).mp _ lift
    apply repair x hx
    simpa only [Nat.cast_ofNat] using no

/-- An unrestricted Hodge criterion with independent local corrections
for every position of one strict arithmetic rank comparison. -/
theorem hodge_iff_repair :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (r : Nat), 0 < r -> forall (v : hodgeClasses Rat Y r)
        (n : Nat) (A : Module.Basis (Sum Unit (Fin n)) Rat (PeriodDomain Y r)),
        integralPeriods Y r A v.val -> repairOdd Y r A v := by
  rw [hodge_iff_dyadic_drop]
  constructor
  next =>
    intro h Y _ _ _ r hr v n A hv
    exact (drop_iff_repair Y r A hr v hv).mp (h Y r hr v n A hv)
  next =>
    intro h Y _ _ _ r hr v n A hv
    exact (drop_iff_repair Y r A hr v hv).mpr (h Y r hr v n A hv)

/-- Preserve every earlier homology class along any prescribed
sequence of further exclusions. -/
def coherentObserver (x : PeriodDomain X p) : Prop :=
  Exists fun A => stablePatch X p A /\
    forall Z : Nat -> Closeds X.left, A <= Z 0 ->
      (forall n, codimAtLeast X p (Z n)) -> forall steps : forall n, Z n <= Z (n+1),
      (forall n, Function.Injective (patchRestriction X p (steps n))) /\
      (Exists fun u : (n : Nat) -> PatchCycles X p (Z n) =>
        (forall n, patchPush X p (Z n) (u n) = x) /\
        forall n, refinePush X p (steps n) (u (n+1)) = u n)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3400 in
/-- The choice of representatives is coherent along the whole tower. -/
theorem coherent_of_lifts (x : PeriodDomain X p) (lift : liftsEverywhere X p x) :
    coherentObserver X p x := by
  refine Exists.elim (stable_open X p) fun A ha => Exists.intro A (And.intro ha.1 ?_)
  intro Z start ok steps
  have later (n : Nat) : A <= Z n := by
    induction n with
    | zero => exact start
    | succ n ih => exact ih.trans (steps n)
  have st (n) := (ha.2 (Z n) (later n) (ok n)).1
  refine And.intro (fun n => stable_restriction X p (st n) (steps n) (ok _)) ?_
  have sections (n) := stable_section X p (st n) (steps n) (ok _)
  choose s hs using sections
  have first := avoidsClosed_of_lifts X p x lift (Z 0) (ok 0)
  refine Exists.elim first.choose_spec fun u0 hu => ?_
  let u : (n : Nat) -> PatchCycles X p (Z n) :=
    Nat.rec (motive := fun n => PatchCycles X p (Z n)) u0 (fun n a => s n a)
  have push (n) : refinePush X p (steps n) (u (n+1)) = u n :=
    DFunLike.congr_fun (hs n) (u n)
  refine Exists.intro u (And.intro ?_ push)
  intro n
  induction n with
  | zero => exact hu
  | succ n ih => rw [<- patchPush_refine X p (steps n), push, ih]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- A single observer defeats the local matrix savings and keeps
the previous plane test at every positive depth. -/
theorem not_hodge_coherent_periods (failure : Not HodgeConjecture) :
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
          liftsEverywhere Y q x /\ coherentObserver Y q x /\ Not (patchSaving Y q x) /\
            forall t : Nat, 0 < t ->
            exactPeriodTest Y q A v x t /\ boundaryPeriods Y q A v x t := by
  refine Exists.elim (not_hodge_boundary_periods failure) (fun Y hy => ?_)
  refine Exists.elim hy (fun integral hi => Exists.elim hi (fun smooth hs => ?_))
  refine Exists.elim hs (fun projective hp => Exists.elim hp (fun q hq => ?_))
  refine Exists.intro Y (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro q ?_))))
  refine And.intro hq.1 ?_
  refine Exists.elim hq.2 (fun v hv => Exists.intro v (And.intro hv.1 ?_))
  refine Exists.elim hv.2 (fun n hn => Exists.elim hn (fun A ha => Exists.elim ha (fun x h => ?_)))
  exact Exists.intro n (Exists.intro A (Exists.intro x (And.intro h.1 (And.intro h.2.1
    (And.intro h.2.2.1 (And.intro (coherent_of_lifts Y q x h.2.2.1)
      (And.intro (fun save => (patchSaving_iff Y q x).mp save h.2.2.1) h.2.2.2)))))))

end
end LegendreTensor.Hodge
