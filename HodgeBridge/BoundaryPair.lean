/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import RatioCollision

/-!
# Point collisions on compact affine boundaries
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

section Affine

open scoped CommRingCat.HomTopology

variable (X : CycleBase) [IsProjective X.hom] (O : X.left.Opens)
    (V : Opens (TopCat.of (ComplexPoint X)))
    (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)

set_option maxHeartbeats 900000 in
include inside in
/-- Two distinct analytic points in an affine open have distinct
evaluations on at least one regular section there. -/
theorem separate_section (aff : IsAffineOpen O) (x y : V) (diff : Not (x = y)) :
    Exists fun s : LocalSection X O =>
      Not (Point.evaluate O s x.val = Point.evaluate O s y.val) := by
  by_contra! same
  let a : Point.OverOpen (X := X) O := Subtype.mk x.val (inside x)
  let b : Point.OverOpen (X := X) O := Subtype.mk y.val (inside y)
  have equal : Point.evaluationHom O a = Point.evaluationHom O b := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    exact (Point.evaluationHom_apply O a s).trans
      ((same s).trans (Point.evaluationHom_apply O b s).symm)
  let W := Set.compl ({y.val} : Set (ComplexPoint X))
  have hw : IsOpen W := isClosed_singleton.isOpen_compl
  rw [Point.analyticTopology, isOpen_iSup_iff] at hw
  let P : X.left.affineOpens := Subtype.mk O aff
  have op := hw P
  rw [isOpen_coinduced, Point.chartTopology, isOpen_induced_iff] at op
  refine Exists.elim op fun S hs => ?_
  have mem : Membership.mem S (Point.evaluationHom O a) := by
    change Membership.mem (Set.preimage (Point.evaluationHom (X := X) (R := Complex) P.val) S) a
    rw [hs.2]
    exact fun h => diff (Subtype.ext h)
  rw [equal] at mem
  change Membership.mem (Set.preimage (Point.evaluationHom (X := X) (R := Complex) P.val) S) b at mem
  rw [hs.2] at mem
  exact mem rfl

end Affine

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (k : Nat) (A : Closeds X.left) (z : X.left)
    (v : AmbientClass X (2*p)) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)
    (U V : Opens (TopCat.of (ComplexPoint X))) (reach : outside X A <= Max.max V U)
    (quiet : transitionOnly p U V (onUnion X p U V v))
    (t : ContinuousMap V Complex) (w : ContinuousMap V Real)
    (move : ContinuousMap (Prod V Complex) V) (r : Real) (collar : diskCollar U V t w move r)
    (mark : forall y : V, w y = 0 ->
      Membership.mem (pointClosed X z : Set X.left) (Point.underlying (X := X) y.val))
    (O : X.left.Opens) (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)

variable (stable : stableBelow X p k A)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
private theorem unit_onto [CompactSpace (markedRim X V t w r)] :
    Function.Surjective (stoneCechUnit : markedRim X V t w r -> rimEnds X V t w r) := by
  intro a
  have closed := (isCompact_range (show Continuous (stoneCechUnit : markedRim X V t w r -> rimEnds X V t w r) from
    continuous_stoneCechUnit)).isClosed
  exact closed.closure_subset (denseRange_stoneCechUnit a)

set_option maxHeartbeats 1500000 in
include hp hz unit reach quiet collar mark stable in
/-- Compactness forces a pair of actual points. They agree on every
reading in the self-adjoint part of the quotient closure. -/
theorem compact_collision [CompactSpace (markedRim X V t w r)] :
    Exists fun x : markedRim X V t w r => Exists fun y : markedRim X V t w r =>
      Not (t x.val = t y.val) /\
      forall h, Membership.mem (rimClosure X O V t w r inside) h ->
        Membership.mem (rimClosure X O V t w r inside) (star h) ->
          h (stoneCechUnit x) = h (stoneCechUnit y) := by
  refine Exists.elim (ratio_collision X p hp k A z v hz u unit U V reach quiet t w move r
    collar mark O inside stable) fun a ha => Exists.elim ha fun b hb =>
    Exists.elim (unit_onto X V t w r a) fun x hx =>
    Exists.elim (unit_onto X V t w r b) fun y hy => ?_
  rw [<- hx, <- hy, endPhase_value, endPhase_value] at hb
  exact Exists.intro x (Exists.intro y hb)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4400 in
include hp hz unit reach quiet collar mark stable in
/-- One conjugate regular section stays a definite distance from
every allowed quotient. The positive distance is existential. -/
theorem conjugate_gap [CompactSpace (markedRim X V t w r)] (aff : IsAffineOpen O) :
    Exists fun s : LocalSection X O => Exists fun d : Real => 0 < d /\
      forall h, Membership.mem (rimRatios X O V t w r inside) h ->
      Exists fun y : markedRim X V t w r =>
        d <= Norm.norm (star (Point.evaluate O s y.val.val) - h (stoneCechUnit y)) := by
  let K := markedRim X V t w r
  let T := rimEnds X V t w r
  let L := rimRatios X O V t w r inside
  refine Exists.elim (compact_collision X p hp k A z v hz u unit U V reach quiet t w move r
    collar mark O inside stable) fun a ha => Exists.elim ha fun b hb =>
    Exists.elim (separate_section X O V inside aff a.val b.val
      (fun e => hb.1 (congrArg t e))) fun s hs => ?_
  let ev := fun y : K => Point.evaluate O s y.val.val
  have ce : Continuous ev := ((continuous_apply 0).comp
    (sectionTuple X O V 1 inside (fun _ => s)).continuous).comp continuous_subtype_val
  let R := Set.range ev
  have compact : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_range ce)
  let g : ContinuousMap T Complex := ContinuousMap.mk
    (fun a => (stoneCechExtend ce.rangeFactorization a).val)
    (continuous_subtype_val.comp (continuous_stoneCechExtend ce.rangeFactorization))
  have val (y : K) : g (stoneCechUnit y) = ev y :=
    congrArg Subtype.val (stoneCechExtend_stoneCechUnit ce.rangeFactorization y)
  have mem : Membership.mem L g := by
    refine Exists.intro s (Exists.intro 1 ?_)
    intro y e
    change Not (e 1 = 0) /\ e s = g (stoneCechUnit y) * e 1
    rw [map_one, mul_one, val]
    exact And.intro one_ne_zero (rimEval_value X O V inside _ _)
  have bad : Not (Membership.mem (closure (L : Set (ContinuousMap T Complex))) (star g)) := by
    rw [<- Subalgebra.topologicalClosure_coe]
    intro hit
    exact hs ((val a).symm.trans ((hb.2 g (L.le_topologicalClosure mem) hit).trans (val b)))
  have far : Exists fun d : Real => 0 < d /\
      forall h, Membership.mem L h -> d <= dist (star g) h := by
    by_contra! near
    exact bad (Metric.mem_closure_iff.mpr near)
  refine Exists.elim far fun d hd => Exists.intro s (Exists.intro d (And.intro hd.1 ?_))
  intro h mh
  by_contra! close
  apply (not_lt_of_ge (hd.2 h mh))
  apply (ContinuousMap.dist_lt_iff hd.1).mpr
  intro a
  refine Exists.elim (unit_onto X V t w r a) fun y hy => ?_
  rw [<- hy, ContinuousMap.star_apply, val, dist_eq_norm]
  exact close y

end
end LegendreTensor.Hodge
