/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import JointPeriods
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.TwoErrorRank

/-!
# Simultaneous arithmetic and real approximation of projected period powers

A different support is allowed at each position of each column. Each
homology input is fixed before reading its two projection periods. The
real and modular errors are measured on the very same word matrix.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

abbrev PeriodWord (m : Nat) := Fin m -> Bool

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

abbrev ReadingSupports (m : Nat) :=
  Fin m -> PeriodWord m -> Closeds (productSpace X X).left

abbrev ReadingInputs {m : Nat} (Z : ReadingSupports X m) :=
  forall i j, Homology Rat (productComplement X X (Z i j)) (2*p)

/-- A row bit selects the tested factor. The input at this column
and position is independent of the row. -/
def projectedBit (v : hodgeClasses Rat X p) (Z : Closeds (productSpace X X).left)
    (c : Homology Rat (productComplement X X Z) (2*p)) (r : Bool) : Rat :=
  jointPeriods X p (hodgeClasses Rat X p) Z
    (if r then Prod.mk 0 v else Prod.mk v 0) c

def periodPower (v : hodgeClasses Rat X p) {m : Nat} (Z : ReadingSupports X m)
    (c : ReadingInputs X p Z) : Matrix (PeriodWord m) (PeriodWord m) Real :=
  Matrix.of fun r j =>
    Finset.univ.prod fun i : Fin m => (projectedBit X p v (Z i j) (c i j) (r i) : Real)

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1200000 in
private theorem projectedBit_apply (v : hodgeClasses Rat X p)
    (Z : Closeds (productSpace X X).left)
    (c : Homology Rat (productComplement X X Z) (2*p)) (r : Bool) :
    projectedBit X p v Z c r =
      if r then rationalPeriod X p v.val (homologyMap Rat (2*p)
        (complementProjection X X Z X (secondProjection X X)) c)
      else rationalPeriod X p v.val (homologyMap Rat (2*p)
        (complementProjection X X Z X (firstProjection X X)) c) := by
  cases r <;> simp only [projectedBit, Bool.false_eq_true, ite_false, ite_true,
    jointPeriods_apply, Submodule.coe_zero, map_zero, LinearMap.zero_apply, add_zero, zero_add]

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1200000 in
/-- One rational observer is chosen before the length and all exclusions. -/
theorem normalized_observer (v : hodgeClasses Rat X p)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val)) :
    Exists fun b : PeriodDomain X p =>
      liftsEverywhere X p b /\ rationalPeriod X p v.val b = 1 := by
  by_contra miss
  apply bad
  apply (algebraic_iff_lift_tests X p v.val).mpr
  intro a ha
  by_contra ne
  let t := Inv.inv (rationalPeriod X p v.val a)
  apply miss
  refine Exists.intro (HSMul.hSMul t a) (And.intro ?_ ?_)
  next =>
    intro x hx
    apply (componentPeriod_zero_iff X p x hx _).mp
    rw [map_smul, (componentPeriod_zero_iff X p x hx a).mpr (ha x hx), smul_zero]
  next =>
    rw [map_smul, smul_eq_mul]
    have cancel (x : Rat) (hx : Not (x = 0)) : Inv.inv x * x = 1 := by simp [hx]
    exact cancel _ ne

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1900000 in
private theorem read_bit (hp : 0 < p) (v : hodgeClasses Rat X p)
    (a : PeriodDomain X p) (lift : liftsEverywhere X p a)
    (one : rationalPeriod X p v.val a = 1)
    (Z : Closeds (productSpace X X).left) (hz : codimAtLeast (productSpace X X) p Z)
    (bit : Bool) :
    Exists fun c : Homology Rat (productComplement X X Z) (2*p) =>
      forall r : Bool, projectedBit X p v Z c r = if r = bit then 1 else 0 := by
  have zero : liftsEverywhere X p 0 := fun _ _ => Exists.intro 0 (map_zero _)
  cases bit
  next =>
    refine Exists.elim (joint_observer X p hp a 0 lift zero Z hz) (fun c h => ?_)
    refine Exists.intro c ?_
    intro r
    rw [projectedBit_apply, h.1, h.2, one, map_zero]
    cases r <;> rfl
  next =>
    refine Exists.elim (joint_observer X p hp 0 a zero lift Z hz) (fun c h => ?_)
    refine Exists.intro c ?_
    intro r
    rw [projectedBit_apply, h.1, h.2, one, map_zero]

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1400000 in
/-- The same observer realizes the identity at every length, even when
the observer must be represented on a different open for each bit. -/
theorem periodPower_identity (hp : 0 < p) (v : hodgeClasses Rat X p)
    (a : PeriodDomain X p) (lift : liftsEverywhere X p a)
    (one : rationalPeriod X p v.val a = 1)
    {m : Nat} (Z : ReadingSupports X m)
    (hz : forall i j, codimAtLeast (productSpace X X) p (Z i j)) :
    Exists fun c : ReadingInputs X p Z => periodPower X p v Z c = 1 := by
  let h (i : Fin m) (j : PeriodWord m) := read_bit X p hp v a lift one (Z i j) (hz i j) (j i)
  let c : ReadingInputs X p Z := fun i j => (h i j).choose
  have read (i : Fin m) (j : PeriodWord m) (r : Bool) :
      projectedBit X p v (Z i j) (c i j) r = if r = j i then 1 else 0 :=
    (h i j).choose_spec r
  refine Exists.intro c ?_
  apply Matrix.ext
  intro u j
  rw [periodPower, Matrix.of_apply, Matrix.one_apply]
  by_cases eq : u = j
  next =>
    subst u
    simp only [read, ite_true, Rat.cast_one, Finset.prod_const_one]
  next =>
    rw [ite_eq_right eq]
    have diff : Exists fun i => Not (u i = j i) := by
      by_contra! h
      exact eq (funext h)
    refine Exists.elim diff (fun i hi => ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [read, ite_eq_right hi, Rat.cast_zero]

/-- A strict saving for a projected period matrix. The two real factors
can depend on all of the input. Their product is charged for its width R
and its common denominator. All logarithms are natural. -/
def periodSaving (v : hodgeClasses Rat X p) {m : Nat} (Z : ReadingSupports X m)
    (c : ReadingInputs X p Z) : Prop :=
  Exists fun base : Nat =>
  Exists fun b : Nat =>
  Exists fun q : Nat =>
  Exists fun e : Real =>
  Exists fun R : Nat =>
  Exists fun U : Matrix (PeriodWord m) (Fin R) Real =>
  Exists fun V : Matrix (Fin R) (PeriodWord m) Real =>
  Exists fun G : Matrix (PeriodWord m) (PeriodWord m) Real =>
    2 <= base /\ 1 <= q /\ 0 <= e /\ e < 1 /\
    (forall i j, Exists fun a : Int => (base : Real)^b * (U * V) i j = a) /\
    (forall i j, Exists fun a : Int => G i j = (base : Real)^q * a) /\
    (periodPower X p v Z c - (U * V + G)).frobeniusSq <= e^2 * (2:Real)^m /\
    ((b:Real) + q) * R * Real.log base <
      (2:Real)^m * ((q * Real.log base - Real.log 2) * (1-e^2) + Real.log 2 - Real.log (1+e))

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1200000 in
/-- For each specified exclusion family there is a single set of
homology inputs that defeats *all* strictly cheaper approximations. -/
theorem periodPower_obstruction (hp : 0 < p) (v : hodgeClasses Rat X p)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val))
    {m : Nat} (Z : ReadingSupports X m)
    (hz : forall i j, codimAtLeast (productSpace X X) p (Z i j)) :
    Exists fun c : ReadingInputs X p Z =>
      periodPower X p v Z c = 1 /\ Not (periodSaving X p v Z c) := by
  refine Exists.elim (normalized_observer X p v bad) (fun a ha => ?_)
  refine Exists.elim (periodPower_identity X p hp v a ha.1 ha.2 Z hz) (fun c hc => ?_)
  refine Exists.intro c (And.intro hc ?_)
  intro h
  refine Exists.elim h (fun base h => Exists.elim h (fun b h => ?_))
  refine Exists.elim h (fun q h => Exists.elim h (fun e h => ?_))
  refine Exists.elim h (fun R h => Exists.elim h (fun U h => ?_))
  refine Exists.elim h (fun V h => Exists.elim h (fun G h => ?_))
  have width : (U * V).rank <= R := (Matrix.rank_mul_le_left U V).trans
    (U.rank_le_card_width.trans (Fintype.card_fin R).le)
  have card : (Fintype.card (PeriodWord m) : Real) = (2:Real)^m := by
    simp [PeriodWord]
  have err := h.2.2.2.2.2.2.1
  rw [hc, <- card] at err
  have bound := Matrix.two_error_rank_log (U * V) G h.1 h.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1 width h.2.2.1 err
  rw [card] at bound
  exact (not_lt_of_ge bound) h.2.2.2.2.2.2.2

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1200000 in
private theorem zero_period_saving (v : hodgeClasses Rat X p)
    {m : Nat} (Z : ReadingSupports X m) (c : ReadingInputs X p Z)
    (zero : periodPower X p v Z c = 0) : periodSaving X p v Z c := by
  refine Exists.intro 2 (Exists.intro 0 (Exists.intro 1 (Exists.intro 0 ?_)))
  refine Exists.intro 0 (Exists.intro 0 (Exists.intro 0 (Exists.intro 0 ?_)))
  refine And.intro (by decide) (And.intro (by decide)
    (And.intro le_rfl (And.intro zero_lt_one ?_)))
  refine And.intro (fun _ _ => Exists.intro 0 (by simp))
    (And.intro (fun _ _ => Exists.intro 0 (by simp)) (And.intro ?_ ?_))
  next => simp [zero, Matrix.frobeniusSq]
  next =>
    have pos := Matrix.two_error_log_coefficient_pos (base := 2) (q := 1)
      (by decide) (by decide) (e := 0) le_rfl zero_lt_one
    rw [Nat.cast_zero, zero_add, mul_zero, zero_mul]
    exact mul_pos (pow_pos (by norm_num : (0:Real) < 2) m) pos

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1900000 in
/-- The entire missing upper bound for a class. Supports may depend
on the class, the column and the position. The approximation itself may
also depend on the chosen homology representatives. -/
theorem algebraic_iff_period_saving (hp : 0 < p) (v : hodgeClasses Rat X p) :
    Membership.mem (algebraicCycleClassSpan X p) v.val <->
      Exists fun m : Nat => 0 < m /\ Exists fun Z : ReadingSupports X m =>
        (forall i j, codimAtLeast (productSpace X X) p (Z i j)) /\
        forall c : ReadingInputs X p Z, periodSaving X p v Z c := by
  constructor
  next =>
    intro alg
    refine Exists.elim (least_joint_image X p hp) (fun W hw => ?_)
    let Z : ReadingSupports X 1 := fun _ _ => W
    refine Exists.intro 1 (And.intro (by decide) (Exists.intro Z
      (And.intro (fun _ _ => hw.1) ?_)))
    intro c
    apply zero_period_saving X p v Z c
    apply Matrix.ext
    intro u j
    have both := (hw.2 _ _).mp (Exists.intro (c 0 j) (And.intro rfl rfl))
    have a := (algebraic_iff_lift_tests X p v.val).mp alg _ both.1
    have b := (algebraic_iff_lift_tests X p v.val).mp alg _ both.2
    rw [periodPower, Matrix.of_apply, Matrix.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 1))
    rw [projectedBit_apply, a, b, ite_self, Rat.cast_zero]
  next =>
    intro h
    by_contra bad
    refine Exists.elim h (fun _ hm => Exists.elim hm.2 (fun Z hz => ?_))
    refine Exists.elim (periodPower_obstruction X p hp v bad Z hz.1) (fun c hc => ?_)
    exact hc.2 (hz.2 c)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1300000 in
theorem hodge_iff_period_saving :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat), 0 < q -> forall v : hodgeClasses Rat Y q,
        Exists fun m : Nat => 0 < m /\ Exists fun Z : ReadingSupports Y m =>
          (forall i j, codimAtLeast (productSpace Y Y) q (Z i j)) /\
          forall c : ReadingInputs Y q Z, periodSaving Y q v Z c := by
  constructor
  next =>
    intro h Y _ _ _ q hq v
    exact (algebraic_iff_period_saving Y q hq v).mp (h Y q v.property)
  next =>
    intro h Y _ _ _ q v hv
    by_cases zero : q = 0
    next =>
      subst q
      apply (algebraic_iff_difference Y 0 v).mpr
      refine Exists.intro Top.top (And.intro (fun _ _ => ?_) ?_)
      next => rw [Nat.cast_zero]; exact bot_le
      next =>
        intro c
        have eq : complementProjection Y Y Top.top Y (firstProjection Y Y) =
            complementProjection Y Y Top.top Y (secondProjection Y Y) :=
          TopCat.ext (fun x => False.elim (x.property trivial))
        rw [eq]
    have hq := Nat.pos_of_ne_zero zero
    exact (algebraic_iff_period_saving Y q hq (Subtype.mk v hv)).mpr
      (h Y q hq (Subtype.mk v hv))

end
end LegendreTensor.Hodge
