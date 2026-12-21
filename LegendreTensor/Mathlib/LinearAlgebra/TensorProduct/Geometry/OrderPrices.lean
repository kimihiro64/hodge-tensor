/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LinePrices
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.NetworkPrices
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.OrderGaps

/-!
# An attained upper price for every polynomial on an ordered line

A single point prices all labels by span. At that point direct sums of
monomials attain their exponential cost and no other point below the
same Gaussian bound can exceed it. The readers need not form a tree.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.WeightedCut

universe u v w

open Classes

variable {S : Type u} [LinearOrder S] [OrderBot S] [Fintype S]
    {F : Type w} [Field F] {x : S -> Real}
    {f : RingHom (Classes.{u, v, w} S F) NNReal}

open Classical in
/-- An ordinary point below all cut prices for this placement, exact on
every finite nonempty reader set at unit scale. -/
def Attains (x : S -> Real) (f : RingHom (Classes.{u, v, w} S F) NNReal) : Prop :=
  And (Below side (gaussianWeight x) f)
    (forall (R : Finset S) (h : R.Nonempty),
      labelPrice f 1 (fun s => Membership.mem R s) = R.sup' h x - R.inf' h x)

variable [OrderTop S]

open Classical in
/-- Total Gaussian weight of an ordered placement with unit span. -/
theorem gap_total (hx : NetworkWeights (gapMass x)) :
    Finset.univ.sum (gaussianWeight x) = 1 := by
  have e := (gapMass_iff x).mp hx
  have l : Finset.univ.min' (Finset.univ_nonempty : (Finset.univ : Finset S).Nonempty) = Bot.bot :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_univ Bot.bot)) bot_le
  have r : Finset.univ.max' (Finset.univ_nonempty : (Finset.univ : Finset S).Nonempty) = Top.top :=
    le_antisymm le_top (Finset.le_max' _ _ (Finset.mem_univ Top.top))
  rw [gaussian_total, line_width, span_extremes e.1, l, r, e.2]

/-- One point chosen before the reader sets and the tensor polynomials. -/
theorem exists_order_point [Nontrivial S] (F : Type w) [Field F]
    (hx : NetworkWeights (gapMass x)) :
    Exists fun g : RingHom (Classes.{u, v, w} S F) NNReal => Attains x g := by
  classical
  have e := exists_line_below.{u, v, w} (F := F) x
  refine Exists.intro e.choose (And.intro e.choose_spec.1 ?_)
  intro R h
  rw [<- gap_total hx]
  exact e.choose_spec.2 R h

variable {I : Type*} [Fintype I] {J : Type*} {K : I -> Type v} [forall i, Fintype (K i)]
    (R : I -> Finset S) (ne : forall i, (R i).Nonempty)

/-- The logarithmic contribution from one gap to a monomial.
The gap length is applied separately. -/
def gapRow (K : I -> Type v) [forall i, Fintype (K i)]
    (e : I -> Nat) (k : OrderGap S) : Real :=
  Finset.univ.sum fun i =>
    (e i : Real) * (gapHit (R i) (ne i) k * Real.log (Fintype.card (K i)))

omit [OrderTop S] in
/-- Accumulate contributions of the labels before summing the monomials. -/
theorem quote_spans (K : I -> Type v) [forall i, Fintype (K i)] (hx : Monotone x)
    (s : Finset J) (e : J -> I -> Nat) :
    networkQuote K s e (fun i => (R i).sup' (ne i) x - (R i).inf' (ne i) x) =
      s.sum fun j => Real.exp
        (Finset.univ.sum fun k => gapMass x k * gapRow R ne K (e j) k) := by
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg Real.exp
  simp only [span_gaps hx, gapRow, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc (gapMass x k), mul_left_comm]

omit [OrderTop S] in
/-- Exact direct sum value at any point attaining the label prices.
The row index counts repetitions separately. -/
theorem Attains.eval_sum (h : Attains x f) (hx : Monotone x)
    (z : (i : I) -> K i) (s : Finset J) (e : J -> I -> Nat) :
    (f (s.sum fun j => networkRow F (fun i t => Membership.mem (R i) t) z (e j)) : Real) =
      s.sum fun j => Real.exp
        (Finset.univ.sum fun k => gapMass x k * gapRow R ne K (e j) k) := by
  rw [networkQuote_eval f h.1.1 (R := fun i t => Membership.mem (R i) t) (fun i => ne i)]
  rw [show (fun i => labelPrice f 1 (fun t => Membership.mem (R i) t)) =
    (fun i => (R i).sup' (ne i) x - (R i).inf' (ne i) x) from funext fun i => h.2 _ (ne i)]
  exact quote_spans R ne K hx s e

omit [OrderTop S] in
/-- The log of a single product before subtraction of the costs. -/
theorem Attains.log_row (h : Attains x f) (hx : Monotone x)
    (z : (i : I) -> K i) (e : I -> Nat) :
    Real.log (f (networkRow F (fun i t => Membership.mem (R i) t) z e) : Real) =
      Finset.univ.sum fun k => gapMass x k * gapRow R ne K e k := by
  have single := h.eval_sum R ne hx z ({()} : Finset Unit) (fun _ => e)
  simp only [Finset.sum_singleton] at single
  rw [single, Real.log_exp]

include ne in
open Classical in
/-- This same point maximizes every such polynomial over all points
below the Gaussian price for this placement. A local restriction of
a direct sum can only decrease its point value. -/
theorem Attains.maximum (h : Attains x f) (hx : NetworkWeights (gapMass x))
    (z : (i : I) -> K i) (s : Finset J) (e : J -> I -> Nat)
    (g : RingHom (Classes.{u, v, w} S F) NNReal) (hg : Below side (gaussianWeight x) g) :
    let A := s.sum fun j => networkRow F (fun i t => Membership.mem (R i) t) z (e j)
    g A <= f A := by
  classical
  apply NNReal.coe_le_coe.mp
  rw [networkQuote_eval g hg.1 (R := fun i t => Membership.mem (R i) t) (fun i => ne i),
    networkQuote_eval f h.1.1 (R := fun i t => Membership.mem (R i) t) (fun i => ne i)]
  apply networkQuote_mono z
  intro i
  rw [h.2 _ (ne i)]
  have l := hg.line_le x (fun t => Membership.mem (R i) t) (ne i)
    (l := (R i).inf' (ne i) x) (r := (R i).sup' (ne i) x)
    (fun t ht => And.intro (Finset.inf'_le x ht) (Finset.le_sup' x ht))
  rwa [gap_total hx] at l

end TensorGeometry.WeightedCut

end
