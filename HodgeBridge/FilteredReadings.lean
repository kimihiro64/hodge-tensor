/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PrimeProducts

/-!
# Reducing the projected period equations over a field

Test a proposed rank gain on the same columns as the real obstruction.
The two filtered witnesses come from the upstream hypercohomology groups.
Only the cleared period equations are tested for preservation. No map
from all complex coefficients to a finite field is presumed.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

abbrev FilteredSource := FilteredDeRhamHypercohomology X p (2*p : Nat)

def filteredPair (v : hodgeClasses Rat X p) (s t : FilteredSource X p) : Prop :=
  let F := filteredToDeRhamCohomology X p (2*p : Nat)
  let u := fieldToDeRhamCohomologyLinear Rat X (2*p) v.val
  F s = u /\ F t = deRhamConj X (2*p : Nat) u

omit [IsProjective X.hom] in
/-- A common division of both filtered representatives can be chosen
before the supports or the period tests. The representatives of the
original class may vary with the denominator. -/
theorem divided_filtered_pair (v : hodgeClasses Rat X p) (D : Nat) (pos : 0 < D) :
    Exists fun w : hodgeClasses Rat X p =>
    Exists fun s : FilteredSource X p => Exists fun t : FilteredSource X p =>
      HSMul.hSMul D w.val = v.val /\ filteredPair X p w s t /\
      filteredPair X p v (HSMul.hSMul D s) (HSMul.hSMul D t) := by
  let w : hodgeClasses Rat X p := HSMul.hSMul (Inv.inv (D:Rat)) v
  have clear : HSMul.hSMul D w.val = v.val := by
    rw [<- Nat.cast_smul_eq_nsmul Rat]
    change HSMul.hSMul (D:Rat) (HSMul.hSMul (Inv.inv (D:Rat)) v.val) = v.val
    rw [smul_smul]
    simp [Nat.cast_ne_zero.mpr pos.ne']
  let F := filteredToDeRhamCohomology X p (2*p : Nat)
  let u := fieldToDeRhamCohomologyLinear Rat X (2*p) w.val
  have left : Exists fun s => F s = u := w.property.1
  have right : Exists fun t => F t = deRhamConj X (2*p : Nat) u := w.property.2
  refine Exists.elim left (fun s hs => Exists.elim right (fun t ht => ?_))
  refine Exists.intro w (Exists.intro s (Exists.intro t
    (And.intro clear (And.intro (And.intro hs ht) ?_))))
  change F (HSMul.hSMul D s) = fieldToDeRhamCohomologyLinear Rat X (2*p) v.val /\
    F (HSMul.hSMul D t) = deRhamConj X (2*p : Nat)
      (fieldToDeRhamCohomologyLinear Rat X (2*p) v.val)
  simp only [<- clear, map_nsmul, hs, ht, u, and_self]

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1500000 in
theorem periodPower_clear (v w : hodgeClasses Rat X p) (D : Nat)
    (clear : HSMul.hSMul D w.val = v.val) {m : Nat} (Z : ReadingSupports X m)
    (c : ReadingInputs X p Z) (r j : PeriodWord m) :
    (D:Real)^m * periodPower X p w Z c r j = periodPower X p v Z c r j := by
  have step (i : Fin m) :
      (D:Rat) * projectedBit X p w (Z i j) (c i j) (r i) =
      projectedBit X p v (Z i j) (c i j) (r i) := by
    have eq := projected_pair X p w (Z i j) (c i j)
    have eq' := projected_pair X p v (Z i j) (c i j)
    cases r i
    next =>
      rw [eq.1, eq'.1, <- clear, <- Nat.cast_smul_eq_nsmul Rat,
        map_smul, LinearMap.smul_apply, smul_eq_mul]
    next =>
      rw [eq.2, eq'.2, <- clear, <- Nat.cast_smul_eq_nsmul Rat,
        map_smul, LinearMap.smul_apply, smul_eq_mul]
  have prod : Finset.univ.prod (fun _ : Fin m => (D:Real)) = (D:Real)^m := by simp
  rw [periodPower, periodPower, Matrix.of_apply, Matrix.of_apply, <- prod, <- Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [<- step i, Rat.cast_mul, Rat.cast_natCast]

/-- The minimal transfer test on these entries. Whenever the real entry
clears to an integer, its image must give the same integer in the field. -/
def preservesWords (w : hodgeClasses Rat X p) (D : Nat) {m : Nat}
    (Z : ReadingSupports X m) (c : ReadingInputs X p Z) {K : Type} [Field K]
    (A : Matrix (PeriodWord m) (PeriodWord m) K) : Prop :=
  forall i j, forall z : Int, (D:Real)^m * periodPower X p w Z c i j = z ->
    (D:K)^m * A i j = z

/-- Exact cost of preserving the cleared entries. A bad characteristic
prevents transfer. Every valid transfer has full rank. -/
theorem rank_of_cleared_words (w : hodgeClasses Rat X p) (D : Nat) {m : Nat}
    (Z : ReadingSupports X m) (c : ReadingInputs X p Z)
    (idn : forall i j, (D:Real)^m * periodPower X p w Z c i j =
      if i = j then 1 else 0) (K : Type) [Field K] :
    ((Exists fun A : Matrix (PeriodWord m) (PeriodWord m) K =>
      preservesWords X p w D Z c A) <-> Not ((D:K)^m = 0)) /\
    forall A : Matrix (PeriodWord m) (PeriodWord m) K,
      preservesWords X p w D Z c A -> A.rank = 2^m := by
  have inv (A : Matrix (PeriodWord m) (PeriodWord m) K) (h : preservesWords X p w D Z c A) :
      HSMul.hSMul ((D:K)^m) A = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have eq := h i j (if i = j then 1 else 0) (by rw [idn, Int.cast_ite, Int.cast_one, Int.cast_zero])
    rw [Int.cast_ite, Int.cast_one, Int.cast_zero] at eq
    exact eq
  constructor
  next =>
    constructor
    next =>
      intro h zero
      refine Exists.elim h (fun A ha => ?_)
      let i : PeriodWord m := fun _ => false
      have eq := congrArg (fun M : Matrix (PeriodWord m) (PeriodWord m) K => M i i) (inv A ha)
      simp [zero] at eq
    next =>
      intro nz
      refine Exists.intro (HSMul.hSMul (Inv.inv ((D:K)^m))
        (1 : Matrix (PeriodWord m) (PeriodWord m) K)) ?_
      intro i j z hz
      have e : (if i = j then 1 else 0 : Int) = z := by
        apply (show Function.Injective (fun t : Int => (t:Real)) from Int.cast_injective)
        change ((if i = j then 1 else 0 : Int):Real) = (z:Real)
        rw [Int.cast_ite, Int.cast_one, Int.cast_zero, <- hz, idn]
      rw [Matrix.smul_apply, smul_eq_mul, <- mul_assoc, Matrix.one_apply,
        <- e, Int.cast_ite, Int.cast_one, Int.cast_zero]
      simp [nz]
  next =>
    intro A ha
    have lo := Matrix.rank_mul_le_left A (HSMul.hSMul ((D:K)^m)
      (1 : Matrix (PeriodWord m) (PeriodWord m) K))
    rw [Matrix.mul_smul, Matrix.mul_one, inv A ha, Matrix.rank_one] at lo
    have eq := le_antisymm A.rank_le_card_width lo
    rw [eq]
    change Fintype.card (Fin m -> Bool) = 2^m
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The same pair of filtered lifts is used for all lengths. The same
columns defeat the real saving and every rank-lowering field transfer
that respects their cleared equations. -/
def fullRankReadings (v : hodgeClasses Rat X p) : Prop :=
  forall D : Nat, 0 < D ->
  Exists fun w : hodgeClasses Rat X p =>
  Exists fun s : FilteredSource X p => Exists fun t : FilteredSource X p =>
    HSMul.hSMul D w.val = v.val /\ filteredPair X p w s t /\
    filteredPair X p v (HSMul.hSMul D s) (HSMul.hSMul D t) /\
    forall (m : Nat) (Z : ReadingSupports X m),
      (forall i j, codimAtLeast (productSpace X X) p (Z i j)) ->
      Exists fun c : ReadingInputs X p Z =>
        periodPower X p v Z c = 1 /\ Not (periodSaving X p v Z c) /\
        (forall i j, (D:Real)^m * periodPower X p w Z c i j = if i = j then 1 else 0) /\
        forall (K : Type) [Field K],
          ((Exists fun A : Matrix (PeriodWord m) (PeriodWord m) K =>
            preservesWords X p w D Z c A) <-> Not ((D:K)^m = 0)) /\
          forall A : Matrix (PeriodWord m) (PeriodWord m) K,
            preservesWords X p w D Z c A -> A.rank = 2^m

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem fullRankReadings_of_failure (hp : 0 < p) (v : hodgeClasses Rat X p)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val)) :
    fullRankReadings X p v := by
  intro D pos
  refine Exists.elim (divided_filtered_pair X p v D pos) (fun w hw => ?_)
  refine Exists.elim hw (fun s hs => Exists.elim hs (fun t ht => ?_))
  refine Exists.intro w (Exists.intro s (Exists.intro t
    (And.intro ht.1 (And.intro ht.2.1 (And.intro ht.2.2 ?_)))))
  intro m Z hz
  refine Exists.elim (periodPower_obstruction X p hp v bad Z hz) (fun c hc => ?_)
  have eq (i j : PeriodWord m) : (D:Real)^m * periodPower X p w Z c i j =
      if i = j then 1 else 0 := by
    rw [periodPower_clear X p v w D ht.1, hc.1, Matrix.one_apply]
  exact Exists.intro c (And.intro hc.1 (And.intro hc.2 (And.intro eq
    (fun K _ => rank_of_cleared_words X p w D Z c eq K))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- A counterexample forces this phenomenon for one variety, one
positive codimension and one Hodge class simultaneously. -/
theorem not_hodge_full_rank_readings (failure : Not HodgeConjecture) :
    Exists fun Y : CycleBase =>
    Exists fun integral : IsIntegral Y.left =>
    Exists fun smooth : Smooth Y.hom =>
    Exists fun projective : IsProjective Y.hom =>
    Exists fun q : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      0 < q /\ Exists fun v : hodgeClasses Rat Y q =>
        Not (Membership.mem (algebraicCycleClassSpan Y q) v.val) /\ fullRankReadings Y q v := by
  by_contra miss
  apply failure
  apply hodge_iff_period_saving.mpr
  intro Y integral smooth projective q hq v
  apply (algebraic_iff_period_saving Y q hq v).mp
  by_contra bad
  apply miss
  refine Exists.intro Y (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro q ?_))))
  exact And.intro hq (Exists.intro v (And.intro bad (fullRankReadings_of_failure Y q hq v bad)))

end
end LegendreTensor.Hodge
