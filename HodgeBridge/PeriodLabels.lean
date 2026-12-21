/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.RowLabels
import PeriodPowers

/-!
# Two simultaneous obstructions on the same period matrix

One may choose between a small-width representation and a matrix
depending on few row labels, even after seeing the homology inputs.
Only the second comparison omits any denominator bound.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

/-- Counting the selected second projections gives m+1 possible labels. -/
def wordWeight {m : Nat} (w : PeriodWord m) : Fin (m+1) :=
  Fin.mk (Finset.univ.filter fun i => w i = true).card
    (Nat.lt_succ_of_le (by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_filter_le Finset.univ (fun i => w i = true))))

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

/-- The main term can take arbitrary real values but can only see k row
labels. The integral correction is allowed to distinguish every row. -/
def labelSaving (v : hodgeClasses Rat X p) {m : Nat} (Z : ReadingSupports X m)
    (c : ReadingInputs X p Z) : Prop :=
  Exists fun k : Nat =>
  Exists fun label : PeriodWord m -> Fin k =>
  Exists fun A : Matrix (PeriodWord m) (PeriodWord m) Real =>
  Exists fun G : Matrix (PeriodWord m) (PeriodWord m) Real =>
  Exists fun M : Nat =>
    2 <= M /\
    (forall i j, label i = label j -> forall t, A i t = A j t) /\
    (forall i j, Exists fun a : Int => G i j = (M:Real) * a) /\
    (periodPower X p v Z c - (A + G)).frobeniusSq + k < (2:Real)^m

set_option maxRecDepth 3800 in
/-- The same inputs defeat both strategies, with no requirement that
the row labels or the modulus be selected before the inputs. -/
theorem periodPower_costs (hp : 0 < p) (v : hodgeClasses Rat X p)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val))
    {m : Nat} (Z : ReadingSupports X m)
    (hz : forall i j, codimAtLeast (productSpace X X) p (Z i j)) :
    Exists fun c : ReadingInputs X p Z =>
      Not (periodSaving X p v Z c) /\ Not (labelSaving X p v Z c) := by
  refine Exists.elim (periodPower_obstruction X p hp v bad Z hz) (fun c hc => ?_)
  refine Exists.intro c (And.intro hc.2 ?_)
  intro h
  refine Exists.elim h (fun k h => Exists.elim h (fun label h => ?_))
  refine Exists.elim h (fun A h => Exists.elim h (fun G h => ?_))
  refine Exists.elim h (fun M h => ?_)
  have low := Matrix.card_le_frobeniusSq_add_labels A G label h.2.1 M h.1 h.2.2.1
  rw [<- hc.1, Fintype.card_fin] at low
  have card : (Fintype.card (PeriodWord m) : Real) = (2:Real)^m := by
    simp [PeriodWord]
  rw [card] at low
  exact (not_lt_of_ge low) h.2.2.2

set_option maxRecDepth 3800 in
/-- Grouping by Hamming weight incurs squared error at least 2^m-(m+1)
on one choice of inputs, even with entrywise modular corrections. -/
theorem periodPower_weight_cost (hp : 0 < p) (v : hodgeClasses Rat X p)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val))
    {m : Nat} (Z : ReadingSupports X m)
    (hz : forall i j, codimAtLeast (productSpace X X) p (Z i j)) :
    Exists fun c : ReadingInputs X p Z =>
      Not (periodSaving X p v Z c) /\
      forall (A G : Matrix (PeriodWord m) (PeriodWord m) Real) (M : Nat), 2 <= M ->
        (forall i j, wordWeight i = wordWeight j -> forall t, A i t = A j t) ->
        (forall i j, Exists fun a : Int => G i j = (M:Real) * a) ->
        (2:Real)^m <= (periodPower X p v Z c - (A + G)).frobeniusSq + (m+1:Nat) := by
  refine Exists.elim (periodPower_costs X p hp v bad Z hz) (fun c hc => ?_)
  refine Exists.intro c (And.intro hc.1 ?_)
  intro A G M hm same high
  apply le_of_not_gt
  intro lt
  exact hc.2 (Exists.intro (m+1) (Exists.intro wordWeight (Exists.intro A
    (Exists.intro G (Exists.intro M (And.intro hm (And.intro same (And.intro high lt))))))))

set_option maxRecDepth 3800 in
/-- The geometric construction can choose its type of approximation
separately for each array of homology inputs. -/
theorem hodge_iff_period_or_label_saving :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat), 0 < q -> forall v : hodgeClasses Rat Y q,
        Exists fun m : Nat => 0 < m /\ Exists fun Z : ReadingSupports Y m =>
          (forall i j, codimAtLeast (productSpace Y Y) q (Z i j)) /\
          forall c : ReadingInputs Y q Z,
            periodSaving Y q v Z c \/ labelSaving Y q v Z c := by
  constructor
  next =>
    intro h Y _ _ _ q hq v
    refine Exists.elim (hodge_iff_period_saving.mp h Y q hq v) (fun m hm => ?_)
    refine Exists.elim hm.2 (fun Z hz => ?_)
    exact Exists.intro m (And.intro hm.1 (Exists.intro Z
      (And.intro hz.1 (fun c => Or.inl (hz.2 c)))))
  next =>
    intro h
    apply hodge_iff_period_saving.mpr
    intro Y _ _ _ q hq v
    apply (algebraic_iff_period_saving Y q hq v).mp
    by_contra bad
    refine Exists.elim (h Y q hq v) (fun _ hm => Exists.elim hm.2 (fun Z hz => ?_))
    refine Exists.elim (periodPower_costs Y q hq v bad Z hz.1) (fun c hc => ?_)
    exact Or.elim (hz.2 c) hc.1 hc.2

end
end LegendreTensor.Hodge
