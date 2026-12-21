/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightedCut
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Proper threshold cuts of a finite family of real coordinates

The convention is to put sites at the threshold on its lower side.
Each nontrivial split occupies one half-open interval of thresholds,
possibly empty. Its length is a weight for the finite cut price. Tied
coordinates require neither a perturbation nor a choice of ordering.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

namespace WeightedCut

open MeasureTheory

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Possible lower sides of proper cuts. -/
abbrev Cut (S : Type*) [Fintype S] [DecidableEq S] :=
  {p : Finset S // And p.Nonempty (Finset.univ \ p).Nonempty}

/-- The side predicate read by the flattening. -/
def side (P : Cut S) (s : S) : Prop := Membership.mem P.val s

/-- Both sides are inhabited, even if this particular cut has zero weight. -/
theorem proper_side : Proper (side (S := S)) := by
  intro P
  exact And.intro
    (Nonempty.intro (Subtype.mk _ P.property.1.choose_spec))
    (Nonempty.intro (Subtype.mk _ (Finset.mem_sdiff.mp P.property.2.choose_spec).2))

variable (u : S -> Real)

/-- All thresholds that give exactly this lower side. -/
def cell (P : Cut S) : Set Real :=
  Set.Ico (P.val.sup' P.property.1 u) ((Finset.univ \ P.val).inf' P.property.2 u)

/-- Lebesgue length of a threshold interval. -/
def length (P : Cut S) : Real :=
  max ((Finset.univ \ P.val).inf' P.property.2 u - P.val.sup' P.property.1 u) 0

/-- A cell with endpoints in reverse order contributes zero. -/
theorem length_nonneg (P : Cut S) : 0 <= length u P := le_max_right _ _

/-- The positive part in the weight is exactly Lebesgue measure. -/
theorem cell_length (P : Cut S) : volume.real (cell u P) = length u P :=
  Real.volume_real_Ico

/-- Endpoint test with the weak inequality on the lower side. -/
theorem cell_iff (P : Cut S) (t : Real) :
    cell u P t <-> forall s, side P s <-> u s <= t := by
  change And (_ <= t) (t < _) <-> _
  rw [Finset.sup'_le_iff, Finset.lt_inf'_iff]
  constructor
  next =>
    intro h s
    refine Iff.intro (h.1 s) (fun le => ?_)
    by_contra no
    exact (h.2 s (Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ _) no))).not_ge le
  next =>
    intro h
    exact And.intro (fun s => (h s).mp) (fun s hs => lt_of_not_ge
      (fun le => (Finset.mem_sdiff.mp hs).2 ((h s).mpr le)))

/-- A threshold cannot belong to two different cells. -/
theorem disjoint_cells : Pairwise (fun P Q => Disjoint (cell u P) (cell u Q)) := by
  intro P Q ne
  apply Set.disjoint_left.mpr
  intro t hp hq
  apply ne
  apply Subtype.ext
  apply Finset.ext
  intro s
  exact ((cell_iff u P t).mp hp s).trans ((cell_iff u Q t).mp hq s).symm

variable (I : Finset S) (hi : I.Nonempty)

open Classical in
/-- Proper splits having readers on both sides. -/
def crossingCuts : Finset (Cut S) :=
  Finset.univ.filter fun P => Separates (side P) (fun s => Membership.mem I s)

/-- The union of the separating cells is exactly the reader range. -/
theorem cells_cover :
    Set.iUnion (fun P => Set.iUnion (fun _ : Membership.mem (crossingCuts I) P => cell u P)) =
      Set.Ico (I.inf' hi u) (I.sup' hi u) := by
  classical
  ext t
  rw [Set.mem_Ico, Finset.inf'_le_iff, Finset.lt_sup'_iff]
  constructor
  next =>
    intro h
    have ex := Set.mem_iUnion.mp h
    let P := ex.choose
    have sub := Set.mem_iUnion.mp ex.choose_spec
    have split : Separates (side P) (fun s => Membership.mem I s) :=
      (Finset.mem_filter.mp sub.choose).2
    have loc := (cell_iff u P t).mp sub.choose_spec
    exact And.intro
      (Exists.intro _ (And.intro split.1.choose_spec.2 ((loc _).mp split.1.choose_spec.1)))
      (Exists.intro _ (And.intro split.2.choose_spec.2 (lt_of_not_ge
        (fun le => split.2.choose_spec.1 ((loc _).mpr le)))))
  next =>
    intro h
    let p := Finset.univ.filter fun s => u s <= t
    have mem (s : S) : Membership.mem p s <-> u s <= t := by simp [p]
    have l := (mem _).mpr h.1.choose_spec.2
    have r : Not (Membership.mem p h.2.choose) :=
      fun hp => h.2.choose_spec.2.not_ge ((mem _).mp hp)
    let P : Cut S := Subtype.mk p (And.intro (Exists.intro _ l)
      (Exists.intro _ (Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ _) r))))
    have split : Separates (side P) (fun s => Membership.mem I s) :=
      And.intro (Exists.intro _ (And.intro l h.1.choose_spec.1))
        (Exists.intro _ (And.intro r h.2.choose_spec.1))
    have hit : Membership.mem (crossingCuts I) P :=
      Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) split)
    exact Set.mem_iUnion_of_mem P (Set.mem_iUnion_of_mem hit ((cell_iff u P t).mpr mem))

open Classical in
/-- Exact mass with the positive part, valid for any nonempty reader set. -/
theorem length_mass :
    mass side (length u) (fun s => Membership.mem I s) = I.sup' hi u - I.inf' hi u := by
  classical
  have disj : Set.PairwiseDisjoint (crossingCuts I : Set (Cut S)) (cell u) :=
    fun _ _ _ _ ne => disjoint_cells u ne
  have parts := measureReal_biUnion_finset disj (fun _ _ => measurableSet_Ico)
    (fun P _ => show Not (volume (cell u P) = _) from by
      rw [cell, Real.volume_Ico]
      exact ENNReal.ofReal_ne_top)
  rw [cells_cover u I hi, Real.volume_real_Ico_of_le
    ((Finset.inf'_le u hi.choose_spec).trans (Finset.le_sup' u hi.choose_spec))] at parts
  simp only [cell_length, crossingCuts, Finset.sum_filter] at parts
  exact parts.symm

open Classical in
/-- The full reader set is separated by every proper cut. -/
theorem full_mass (w : Cut S -> Real) :
    mass side w (fun s => Membership.mem (Finset.univ : Finset S) s) =
      Finset.univ.sum w := by
  classical
  apply Finset.sum_congr rfl
  intro P _
  have h := proper_side P
  have e : Separates (side P) (fun s => Membership.mem (Finset.univ : Finset S) s) :=
    And.intro
      (Exists.intro _ (And.intro (Classical.choice h.1).property (Finset.mem_univ _)))
      (Exists.intro _ (And.intro (Classical.choice h.2).property (Finset.mem_univ _)))
  exact ite_eq_left e

variable {X : S -> Type*} [forall s, Fintype (X s)]

open Classical in
private theorem trivial_log (p : S -> Prop) (A : Tensor Real X)
    (h : Not (And (Exists p) (Exists fun s => Not (p s)))) :
    Real.log (flatten p A).rank = 0 := by
  classical
  have small : (flatten p A).rank <= 1 := by
    by_cases hs : Exists p
    case pos =>
      refine (Matrix.rank_le_card_width _).trans (Fintype.card_le_one_iff.mpr ?_)
      intro a b
      funext s
      exact (h (And.intro hs (Exists.intro s.val s.property))).elim
    case neg =>
      refine (Matrix.rank_le_card_height _).trans (Fintype.card_le_one_iff.mpr ?_)
      intro a b
      funext s
      exact (hs (Exists.intro s.val s.property)).elim
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with z | z <;> simp [z]

open Classical in
/-- The actual logarithmic rank as a function of the threshold.
Trivial cuts have log rank zero, including for the zero tensor. -/
def thresholdLog (A : Tensor Real X) (t : Real) : Real :=
  Real.log (flatten (fun s => u s <= t) A).rank

open Classical in
private theorem decompose (A : Tensor Real X) (t : Real) :
    thresholdLog u A t = Finset.univ.sum fun P : Cut S =>
      (cell u P).indicator (fun _ => Real.log (flatten (side P) A).rank) t := by
  classical
  by_cases h : And (Exists fun s => u s <= t) (Exists fun s => Not (u s <= t))
  case pos =>
    let p := Finset.univ.filter fun s => u s <= t
    have mem (s : S) : Membership.mem p s <-> u s <= t := by simp [p]
    let P : Cut S := Subtype.mk p (And.intro
      (Exists.intro _ ((mem _).mpr h.1.choose_spec))
      (Exists.intro _ (Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ _)
        (fun m => h.2.choose_spec ((mem _).mp m))))))
    have hp : Membership.mem (cell u P) t := (cell_iff u P t).mpr mem
    have eq : side P = fun s => u s <= t := funext fun s => propext (mem s)
    rw [Finset.sum_eq_single_of_mem P (Finset.mem_univ _)]
    next =>
      rw [Set.indicator_of_mem hp, eq]
      rfl
    next =>
      intro Q _ ne
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_cells u ne.symm) hp) _
  case neg =>
    rw [thresholdLog, trivial_log _ A h]
    symm
    refine Finset.sum_eq_zero fun P _ => Set.indicator_of_notMem ?_ _
    intro ht
    have eq := (cell_iff u P t).mp ht
    have a := Classical.choice (proper_side P).1
    have b := Classical.choice (proper_side P).2
    exact h (And.intro (Exists.intro _ ((eq _).mp a.property))
      (Exists.intro _ (fun he => b.property ((eq _).mpr he))))

open Classical in
/-- Integrating over all real thresholds recovers the finite price,
including directions with ties and configurations with no proper cuts. -/
theorem threshold_integral (A : Tensor Real X) :
    And (Integrable (thresholdLog u A) volume)
      (integral volume (thresholdLog u A) = price side (length u) A) := by
  classical
  let f (P : Cut S) := (cell u P).indicator (fun _ => Real.log (flatten (side P) A).rank)
  have ok (P : Cut S) (_ : Membership.mem Finset.univ P) : Integrable (f P) volume := by
    apply (integrable_indicator_iff (show MeasurableSet (cell u P) from measurableSet_Ico)).mpr
    refine integrableOn_const ?_
    rw [cell, Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  rw [show thresholdLog u A = fun t => Finset.univ.sum (fun P => f P t) from
    funext (decompose u A)]
  refine And.intro (integrable_finsetSum _ ok) ?_
  rw [integral_finsetSum _ ok]
  refine Finset.sum_congr rfl fun P _ => ?_
  unfold f
  rw [integral_indicator_const _ (show MeasurableSet (cell u P) from measurableSet_Ico),
    cell_length, smul_eq_mul]
  exact congrArg (fun t => length u P * Real.log (@Matrix.rank _ _ Real t _ (flatten (side P) A)))
    (Subsingleton.elim _ _)

end WeightedCut

end TensorGeometry

end
