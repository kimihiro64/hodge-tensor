/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.NetworkSimplex

/-!
# Unit-width placements of a finite ordered set

Every nondecreasing placement of span one is a cumulative distribution
of consecutive gap weights up to translation. Zero weights retain tied
sites. The span of any set of readers is the mass of the cuts separating
its readers, even when it omits interior sites.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.WeightedCut

universe u v w

open Classes

variable {S : Type u} [LinearOrder S] [OrderBot S]

/-- Index a gap by the site on its right, even if the gap has length zero. -/
abbrev OrderGap (S : Type u) [LinearOrder S] [OrderBot S] :=
  Subtype (fun s : S => Bot.bot < s)

variable [Fintype S]

/-- Place the first site at zero and sum the gaps up to each subsequent site. -/
def gapPoint (a : OrderGap S -> Real) (s : S) : Real :=
  Finset.univ.sum fun k => if k.val <= s then a k else 0

/-- The largest site strictly below the right endpoint. -/
def gapLeft (k : OrderGap S) : S :=
  (Finset.univ.filter (fun s => s < k.val)).max'
    (Exists.intro Bot.bot (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) k.property)))

/-- Each gap starts strictly before its index in the site order. -/
theorem gapLeft_lt (k : OrderGap S) : gapLeft k < k.val := by
  have ne : (Finset.univ.filter (fun s => s < k.val)).Nonempty :=
    Exists.intro Bot.bot (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) k.property))
  exact (Finset.mem_filter.mp (Finset.max'_mem (Finset.univ.filter
    (fun s => s < k.val)) ne)).2

/-- Every site strictly to the left lies at or before the predecessor. -/
theorem le_gapLeft (k : OrderGap S) {s : S} (h : s < k.val) : s <= gapLeft k :=
  Finset.le_max' (Finset.univ.filter (fun t => t < k.val)) s
    (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) h))

/-- The consecutive differences of a placement. -/
def gapMass (x : S -> Real) (k : OrderGap S) : Real := x k.val - x (gapLeft k)

variable {a : OrderGap S -> Real}

/-- Nonnegative gap lengths give a nondecreasing placement. -/
theorem gapPoint_mono (ha : forall k, 0 <= a k) : Monotone (gapPoint a) := by
  intro s t h
  apply Finset.sum_le_sum
  intro k _
  by_cases e : k.val <= s
  next => rw [ite_eq_left e, ite_eq_left (e.trans h)]
  next => rw [ite_eq_right e]; split <;> first | exact ha k | exact le_rfl

theorem gapPoint_bot (a : OrderGap S -> Real) : gapPoint a Bot.bot = 0 :=
  Finset.sum_eq_zero fun k _ => ite_eq_right k.property.not_ge

theorem gapPoint_top [OrderTop S] (a : OrderGap S -> Real) :
    gapPoint a Top.top = Finset.univ.sum a :=
  Finset.sum_congr rfl fun _ _ => ite_eq_left le_top

/-- Consecutive differences invert accumulation, including at ties. -/
theorem gapMass_gapPoint (a : OrderGap S -> Real) : gapMass (gapPoint a) = a := by
  funext k
  rw [gapMass, gapPoint, gapPoint, <- Finset.sum_sub_distrib, Finset.sum_eq_single k]
  next =>
    rw [ite_eq_left le_rfl, ite_eq_right (gapLeft_lt k).not_ge, sub_zero]
  next =>
    intro i _ ne
    by_cases e : i.val <= k.val
    next =>
      have lt := lt_of_le_of_ne e (fun h => ne (Subtype.ext h))
      rw [ite_eq_left e, ite_eq_left (le_gapLeft k lt), sub_self]
    next =>
      rw [ite_eq_right e, ite_eq_right (fun h => e (h.trans (gapLeft_lt k).le)), sub_self]
  next => simp

/-- Accumulating the differences recovers the placement up to translation. -/
theorem gapPoint_gapMass (x : S -> Real) (s : S) :
    gapPoint (gapMass x) s = x s - x Bot.bot := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    rcases eq_or_lt_of_le (bot_le : Bot.bot <= s) with e | e
    next => rw [<- e, gapPoint_bot, sub_self]
    next =>
      let k : OrderGap S := Subtype.mk s e
      have near := ih (gapLeft k) (gapLeft_lt k)
      have step := congrFun (gapMass_gapPoint (gapMass x)) k
      rw [gapMass, near, gapMass] at step
      change gapPoint (gapMass x) s - _ = x s - _ at step
      linarith only [step]

/-- Gap weights and increasing placements of span one give the same domain. -/
theorem gapMass_iff [OrderTop S] (x : S -> Real) :
    NetworkWeights (gapMass x) <-> And (Monotone x) (x Top.top - x Bot.bot = 1) := by
  have total := gapPoint_gapMass x Top.top
  rw [gapPoint_top] at total
  constructor
  next =>
    intro h
    refine And.intro ?_ (total.symm.trans h.2)
    intro i j hij
    have m := gapPoint_mono h.1 hij
    rw [gapPoint_gapMass, gapPoint_gapMass] at m
    exact (sub_le_sub_iff_right _).mp m
  next =>
    intro h
    exact And.intro (fun k => sub_nonneg.mpr (h.1 (gapLeft_lt k).le)) (total.trans h.2)

omit [Fintype S] [OrderBot S] in
/-- For a nondecreasing coordinate map the first and last readers give the span. -/
theorem span_extremes {x : S -> Real} (hx : Monotone x) (I : Finset S) (ne : I.Nonempty) :
    I.sup' ne x - I.inf' ne x = x (I.max' ne) - x (I.min' ne) := by
  have hi : I.sup' ne x = x (I.max' ne) :=
    le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i h => hx (Finset.le_max' _ i h))
      (Finset.le_sup' x (I.max'_mem ne))
  have lo : I.inf' ne x = x (I.min' ne) :=
    le_antisymm (Finset.inf'_le x (I.min'_mem ne))
      ((Finset.le_inf'_iff _ _).mpr fun i h => hx (Finset.min'_le _ i h))
  rw [hi, lo]

/-- The indicator of a gap lying between the first and last readers. -/
def gapHit (I : Finset S) (ne : I.Nonempty) (k : OrderGap S) : Real :=
  if And (I.min' ne < k.val) (k.val <= I.max' ne) then 1 else 0

/-- The row evaluated on the consecutive differences is the actual span.
No reader is required in the interior of the interval. -/
theorem span_gaps {x : S -> Real} (hx : Monotone x) (I : Finset S) (ne : I.Nonempty) :
    I.sup' ne x - I.inf' ne x =
      Finset.univ.sum fun k => gapMass x k * gapHit I ne k := by
  rw [span_extremes hx]
  have eq : x (I.max' ne) - x (I.min' ne) =
      gapPoint (gapMass x) (I.max' ne) - gapPoint (gapMass x) (I.min' ne) := by
    rw [gapPoint_gapMass, gapPoint_gapMass, sub_sub_sub_cancel_right]
  rw [eq, gapPoint, gapPoint, <- Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rcases le_or_gt k.val (I.min' ne) with h | h
  next =>
    have j := h.trans (Finset.le_max' I _ (I.min'_mem ne))
    simp [gapHit, h, j, h.not_gt]
  next =>
    by_cases j : k.val <= I.max' ne <;> simp [gapHit, h, j, h.not_ge]

end TensorGeometry.WeightedCut

end
