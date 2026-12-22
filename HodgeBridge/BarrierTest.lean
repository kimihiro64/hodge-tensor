/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ChartEscape

/-!
# Vanishing for chart projections after every union-preserving shrink
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace
open scoped Classical

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p k : Nat) (A : Closeds X.left) (z : X.left) (v : AmbientClass X (2*p))
    (clean : cleanComponent X p k v A z) (pos : 0 < k)

set_option maxHeartbeats 1600000 in
include clean pos in
/-- A connected crossing meets the actual overlap, even if the earlier
open no longer contains the whole complement of the stratum. -/
theorem exit_adherent (U V : Opens (TopCat.of (ComplexPoint X)))
    (reach : away X A z <= Max.max V U) (q : ContinuousMap V (ProbeSpace p))
    (cross : canExit X A p V q) (y : V) :
    Membership.mem (closure (Set.range (overlapTuple X p V q U))) (q y) := by
  apply mem_closure_iff.mpr
  intro D op hit
  refine Exists.elim (cross y D op hit) fun G hg =>
    Exists.elim hg.2.2.2.2 fun N hn => Exists.elim hn.2 fun w hw => ?_
  have conn := away_connected X p k A z v clean pos G hg.1 hg.2.2.1
  let F := Min.min G (away X A z)
  have cover : (F : Set (ComplexPoint X)) <=
      Union.union (V : Set (ComplexPoint X)) (U : Set (ComplexPoint X)) :=
    fun _ h => reach h.2
  refine Exists.elim (away_meets X p k A z v clean pos (Min.min G V)
    (inf_le_left.trans hg.1) y.val (And.intro hg.2.1 y.property)) fun a ha =>
    Exists.elim (away_meets X p k A z v clean pos (Min.min G N)
      (inf_le_left.trans hg.1) w (And.intro hw.2 hw.1)) fun b hb => ?_
  have ub : Membership.mem U b := Or.resolve_left (reach hb.2) (hn.1 _ hb.1.2)
  refine Exists.elim (conn V U V.isOpen U.isOpen cover
    (Exists.intro a (And.intro (And.intro ha.1.1 ha.2) ha.1.2))
    (Exists.intro b (And.intro (And.intro hb.1.1 hb.2) ub))) fun t ht => ?_
  let r : (Min.min V U : Opens (TopCat.of (ComplexPoint X))) := Subtype.mk t ht.2
  exact Exists.intro (overlapTuple X p V q U r)
    (And.intro (hg.2.2.2.1 (Subtype.mk t ht.2.1) ht.1.1) (Exists.intro r rfl))

local macro "exactLinkStart" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2081")

set_option maxHeartbeats 1100000 in
include clean pos in
/-- Every separated exterior measurement under the crossing condition
extends over V and kills every matched boundary. -/
theorem exit_zero (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))
    (reach : away X A z <= Max.max V U)
    (q : ContinuousMap V (ProbeSpace p)) (cross : canExit X A p V q)
    (K : Set (ProbeSpace p))
    (gap : forall a, Membership.mem K a ->
      Not (Membership.mem (closure (Set.range (overlapTuple X p V q U))) a))
    (b : OpenGroup (2*p-1) (Min.min V U)) (d : OpenGroup (2*p) (Max.max V U))
    (matchB : matched p hp U V b d) : exteriorReading X p V q U K gap b = 0 := by
  have safe (y : V) : Not (Membership.mem K (q y)) :=
    fun h => gap _ h (exit_adherent X p k A z v clean pos U V reach q cross y)
  let Y := TopCat.of (ComplexPoint X)
  let j := (Opens.toTopCat Y).map (homOfLE (show Min.min V U <= V from inf_le_left))
  let r := exteriorMap (T := (Opens.toTopCat Y).obj V) q K safe
  have kill : homologyMap Rat (2*p-1) j b = 0 := by
    refine Exists.elim matchB fun w hw => ?_
    rw [<- hw.1]
    let P := cutPair V U
    have ex := exactLinkStart (relativeChainShortComplex_shortExact Rat P) (2*p) (2*p-1)
      (by change 2*p-1+1 = 2*p; omega)
    have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex
    exact (he _).mpr (Exists.intro w rfl)
  exact (DFunLike.congr_fun (homologyMap_comp Rat (2*p-1) j r) b).trans
    ((congrArg (homologyMap Rat (2*p-1) r) kill).trans (map_zero _))

variable (d : Nat) [SmoothOfRelativeDimension d X.hom]

set_option maxHeartbeats 1400000 in
include clean pos in
/-- This includes every replacement of the earlier patch with the
same union, even when the replacement was chosen after the tuple. -/
theorem chart_projection_zero (hp : 0 < p) (lt : p < d)
    (U T : Opens (TopCat.of (ComplexPoint X))) (reach : away X A z <= Max.max T U)
    (a : ComplexPoint X) (c : Fin d -> Complex) (r R : Real) (rad : r < R)
    (outer : forall w, Membership.mem (Metric.ball c R) w ->
      Membership.mem (localChart X d a).target w /\
      Membership.mem (outside X A) ((localChart X d a).symm w))
    (inner : forall y : T, Membership.mem (localChart X d a).source y.val /\
      Membership.mem (Metric.ball c r) (localChart X d a y.val))
    (i : Fin p -> Fin d) (q : ContinuousMap T (ProbeSpace p))
    (coords : forall y j, q y j = localChart X d a y.val (i j))
    (K : Set (ProbeSpace p))
    (gap : forall w, Membership.mem K w ->
      Not (Membership.mem (closure (Set.range (overlapTuple X p T q U))) w))
    (b : OpenGroup (2*p-1) (Min.min T U)) (u : OpenGroup (2*p) (Max.max T U))
    (matchB : matched p hp U T b u) : exteriorReading X p T q U K gap b = 0 := by
  have free : Exists fun j => forall l, Not (i l = j) := by
    by_contra none
    have sur : Function.Surjective i := by
      intro j
      by_contra no
      exact none (Exists.intro j (fun l eq => no (Exists.intro l eq)))
    have le := Fintype.card_le_of_surjective i sur
    rw [Fintype.card_fin, Fintype.card_fin] at le
    exact (Nat.not_le_of_lt lt) le
  refine Exists.elim free fun j hj => ?_
  have cross := chart_exit X A p T q (localChart X d a) c r R i rad outer inner coords j hj
  exact exit_zero X p k A z v clean pos hp U T reach q cross K gap b u matchB

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2200000 in
include clean pos in
/-- The actual finite unit lift survives separation, but chart
projections with a spare coordinate give zero on its boundary. -/
theorem witness_chart_zero (hp : 0 < p) (lt : p < d)
    (c : RelativeCohomology Rat (stratumPair X A z) (2*p)) (x : PeriodDomain X p)
    (witness : finiteWitness X p A z c hp v x) :
    Exists fun s : Finset (Label X p A z c) => 2 <= s.card /\
    forall l, Membership.mem s l ->
      let W := addPatches (away X A z) (piece X p A z c) (s.erase l)
      let T := piece X p A z c l
      forall (a : ComplexPoint X) (u : Fin d -> Complex) (r R : Real), r < R ->
        (forall w, Membership.mem (Metric.ball u R) w ->
          Membership.mem (localChart X d a).target w /\
          Membership.mem (outside X A) ((localChart X d a).symm w)) ->
        (forall y : T, Membership.mem (localChart X d a).source y.val /\
          Membership.mem (Metric.ball u r) (localChart X d a y.val)) ->
        forall i : Fin p -> Fin d, Exists fun q : ContinuousMap T (ProbeSpace p) =>
          fromSections X T p q /\ (forall y j, q y j = localChart X d a y.val (i j)) /\
          forall K : Set (ProbeSpace p), IsCompact K -> confined X p W T q K ->
          Exists fun U : Opens (TopCat.of (ComplexPoint X)) =>
            U <= W /\ Max.max T U = Max.max T W /\
            Exists fun gap : forall w, Membership.mem K w ->
              Not (Membership.mem (closure (Set.range (overlapTuple X p T q U))) w) =>
            Exists fun b => Exists fun e => matched p hp U T b e /\
              openHomologyMap (2*p) (show Max.max T U <= Top.top from le_top) e = x /\
              onUnion X p U T v e = 1 /\ exteriorReading X p T q U K gap b = 0 := by
  refine Exists.elim (witness_levels X p hp A z c k pos v clean x witness) fun s hs =>
    Exists.intro s (And.intro hs.1 ?_)
  intro l hl W T a u r R rad outer inner i
  refine Exists.elim (chart_sections X T p d a (fun y => (inner y).1) i) fun q hq =>
    Exists.intro q (And.intro hq.1 (And.intro hq.2 ?_))
  intro K compact conf
  refine Exists.elim (hs.2 l hl q K hq.1 compact conf) fun U hu =>
    Exists.elim hu.2.2 fun gap hg => Exists.elim hg fun b hb => Exists.elim hb fun e he => ?_
  have reach : away X A z <= Max.max T U := by
    rw [hu.2.1]
    exact le_sup_left.trans le_sup_right
  refine Exists.intro U (And.intro hu.1 (And.intro hu.2.1 (Exists.intro gap
    (Exists.intro b (Exists.intro e (And.intro he.1
      (And.intro he.2.1 (And.intro he.2.2.1 ?_))))))))
  exact chart_projection_zero X p k A z v clean pos d hp lt U T reach a u r R rad outer inner i
    q hq.2 K gap b e he.1

end
end LegendreTensor.Hodge
