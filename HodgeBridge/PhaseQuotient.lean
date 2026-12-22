/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import BoundaryPair

/-!
# Using pairwise distinctions in the full Hodge support descent
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

section Conjugation

variable (X : CycleBase) (O : X.left.Opens) (V : Opens (TopCat.of (ComplexPoint X)))
    (t : ContinuousMap V Complex) (w : ContinuousMap V Real) (r : Real)
    (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)

/-- A unit-modulus quotient has conjugate equal to the reverse
quotient. A real-valued one is unchanged under conjugation. -/
theorem conjugate_ratio (h : ContinuousMap (rimEnds X V t w r) Complex)
    (mem : Membership.mem (rimRatios X O V t w r inside) h)
    (shape : (forall y : markedRim X V t w r, star (h (stoneCechUnit y)) = h (stoneCechUnit y)) \/
      (forall y : markedRim X V t w r, Norm.norm (h (stoneCechUnit y)) = 1)) :
    Membership.mem (rimRatios X O V t w r inside) (star h) := by
  refine Or.elim shape (fun real => ?_) (fun circ => ?_)
  next =>
    have eq : star h = h := by
      apply ContinuousMap.ext
      have same : (fun a => (star h) a) = (fun a => h a) :=
        denseRange_stoneCechUnit.equalizer (star h).continuous h.continuous (funext real)
      exact congrFun same
    rw [eq]
    exact mem
  next =>
    refine Exists.elim mem fun f hf => Exists.elim hf fun g hg =>
      Exists.intro g (Exists.intro f ?_)
    intro y e
    let a := h (stoneCechUnit y)
    have unit : Norm.norm a = 1 := circ y
    have nz : Not (a = 0) := norm_pos_iff.mp (zero_lt_one.trans_eq unit.symm)
    have inv : star a * a = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit,
        one_pow, Complex.ofReal_one]
    change Not (e f = 0) /\ e g = star a * e f
    have eq : e f = a * e g := (hg y).2
    rw [eq, <- mul_assoc, inv, one_mul]
    exact And.intro (mul_ne_zero nz (hg y).1) rfl

/-- These readings need no approximation test for the conjugate.
Different pairs can use different real or unit-modulus quotients. -/
def simplePairs : Prop :=
  forall a b : rimEnds X V t w r,
    Not (endPhase X V t w r a = endPhase X V t w r b) ->
      Exists fun h : ContinuousMap (rimEnds X V t w r) Complex =>
        Membership.mem (rimRatios X O V t w r inside) h /\ Not (h a = h b) /\
          ((forall y : markedRim X V t w r, star (h (stoneCechUnit y)) = h (stoneCechUnit y)) \/
            forall y : markedRim X V t w r, Norm.norm (h (stoneCechUnit y)) = 1)

theorem simplePairs.distinguish (simple : simplePairs X O V t w r inside) :
    distinguishesPhase X O V t w r inside := by
  intro a b diff
  refine Exists.elim (simple a b diff) fun h hh => ?_
  have le := (rimRatios X O V t w r inside).le_topologicalClosure
  exact Exists.intro h (And.intro (le hh.1)
    (And.intro (le (conjugate_ratio X O V t w r inside h hh.1 hh.2.2)) hh.2.1))

end Conjugation

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (k : Nat) (A : Closeds X.left) (z : X.left)
    (v : AmbientClass X (2*p))

/-- On the compactification a different reading can be used for
each phase distinction. A compact affine boundary also permits a
direct test on conjugates of individual sections. -/
def ratioSystem : Prop :=
  Exists fun U : Opens (TopCat.of (ComplexPoint X)) =>
  Exists fun V : Opens (TopCat.of (ComplexPoint X)) =>
    outside X A <= Max.max V U /\ transitionOnly p U V (onUnion X p U V v) /\
    Exists fun t : ContinuousMap V Complex =>
    Exists fun w : ContinuousMap V Real =>
    Exists fun move : ContinuousMap (Prod V Complex) V =>
    Exists fun r : Real => diskCollar U V t w move r /\
      (forall y : V, w y = 0 ->
        Membership.mem (pointClosed X z : Set X.left) (Point.underlying (X := X) y.val)) /\
      Exists fun O : X.left.Opens =>
      Exists fun inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val =>
        (distinguishesPhase X O V t w r inside \/ simplePairs X O V t w r inside) \/
        (CompactSpace (markedRim X V t w r) /\ IsAffineOpen O /\
          forall (s : LocalSection X O) (d : Real), 0 < d ->
            Exists fun h => Membership.mem (rimRatios X O V t w r inside) h /\
              forall y : markedRim X V t w r,
                Norm.norm (star (Point.evaluate O s y.val.val) - h (stoneCechUnit y)) < d)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
include hp in
theorem ratio_unstable (hz : Order.coheight z = k) (u : PatchCycles X p A)
    (unit : rationalPeriod X p v (patchPush X p A u) = 1) (data : ratioSystem X p A z v) :
    Not (stableBelow X p k A) := by
  intro stable
  refine Exists.elim data fun U hu => Exists.elim hu fun V hv =>
    Exists.elim hv.2.2 fun t ht => Exists.elim ht fun w hw =>
    Exists.elim hw fun move hm => Exists.elim hm fun r hr =>
    Exists.elim hr.2.2 fun O hO => Exists.elim hO fun inside alt => ?_
  refine Or.elim alt (fun pairs => ?_) (fun approx => ?_)
  next =>
    have sep : distinguishesPhase X O V t w r inside :=
      Or.elim pairs id (simplePairs.distinguish X O V t w r inside)
    refine Exists.elim (ratio_collision X p hp k A z v hz u unit U V hv.1 hv.2.1 t w move r
      hr.1 hr.2.1 O inside stable) fun a ha => Exists.elim ha fun b hb =>
      Exists.elim (sep a b hb.1) fun g hg => hg.2.2 (hb.2 g hg.1 hg.2.1)
  next =>
    have compact : CompactSpace (markedRim X V t w r) := approx.1
    refine Exists.elim (conjugate_gap X p hp k A z v hz u unit U V hv.1 hv.2.1 t w move r
      hr.1 hr.2.1 O inside stable approx.2.1) fun s hs => Exists.elim hs fun d hd =>
      Exists.elim (approx.2.2 s d hd.1) fun h hh =>
      Exists.elim (hd.2 h hh.1) fun y hy => (not_lt_of_ge hy) (hh.2 y)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4500 in
/-- The original convex construction and the quotient construction
can be chosen separately on each stabilized unit. -/
theorem hodge_of_ratios (supply :
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (v : AmbientClass Y (2*q)) (s t : FilteredSource Y q),
        filteredToDeRhamCohomology Y q (2*q : Nat) s =
          fieldToDeRhamCohomologyLinear Rat Y (2*q) v ->
        filteredToDeRhamCohomology Y q (2*q : Nat) t =
          deRhamConj Y (2*q : Nat) (fieldToDeRhamCohomologyLinear Rat Y (2*q) v) ->
        forall k, k < q -> forall A z, cleanComponent Y q k v A z ->
        forall c, stratumReading Y q v A z c -> forall u : PatchCycles Y q A,
          relativeCohomologyEquivDualHomology Rat (stratumPair Y A z) (2*q) c
            ((relativeHomologyProjection Rat (stratumPair Y A z) (2*q)).hom u) = 1 ->
          stableBelow Y q k A -> circleSystem Y q A z v \/ ratioSystem Y q A z v) :
    HodgeConjecture := by
  apply hodge_iff_deeper_drop.mpr
  intro Y _ _ _ q a s t hs ht r lt B y clean c read u hit
  have pos : 0 < q := lt_of_le_of_lt (Nat.zero_le r) lt
  by_cases stable : stableBelow Y q r B
  next =>
    have one := (read u).symm.trans hit
    have pick := supply Y q a s t hs ht r lt B y clean c read u hit stable
    refine Or.elim pick (fun data => ?_) (fun data => ?_)
    next =>
      refine Exists.elim (circle_drop Y q pos r B y a clean.2.1 data u one) fun D hd =>
        Exists.intro D (And.intro hd.2.1 hd.2.2.2.1)
    next =>
      exact (drop_iff_unstable Y q r B).mpr
        (ratio_unstable Y q pos r B y a clean.2.1 u one data)
  next => exact (drop_iff_unstable Y q r B).mpr stable

end
end LegendreTensor.Hodge
