/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import BandCost

/-!
# A single union at a stalled stratum and a local test for support
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : hodgeClasses Rat X p) (s t : FilteredSource X p)
    (U : Opens (TopCat.of (ComplexPoint X))) (A : Closeds X.left)
    (z : X.left) (x : ComplexPoint X) (b : PeriodDomain X p)

variable (pair : filteredPair X p v s t) (maximal : maximalQuiet X p v.val A z U)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5200 in
include maximal in
theorem puncture_of_full (full : fullGerm X A z U x) (below : Order.coheight z < dim X.left) :
    Exists fun O => Exists fun f => punctureAt X z x O f := by
  have bas := X.left.isBasis_affineOpens
  unfold Opens.IsBasis at bas
  refine Exists.elim (bas.exists_subset_of_mem_open
    (Set.mem_univ (Point.underlying (X := X) x)) isOpen_univ) fun S hs =>
    Exists.elim hs.1 fun O ho => ?_
  let V : Opens (TopCat.of (ComplexPoint X)) :=
    Opens.mk (Point.overOpen (X := X) O) (Point.isOpen_overOpen O)
  have hx : Membership.mem V x := by
    change Membership.mem (O : Set X.left) (Point.underlying (X := X) x)
    rw [ho.2]
    exact hs.2.1
  have inside (y : V) : Membership.mem (Point.overOpen (X := X) O) y.val := y.property
  refine Exists.elim (anchor_products X O V inside A z U x full hx below ho.1 1)
    fun g table => Exists.elim table.2 fun y hy =>
    Exists.elim (section_levels X O V inside (g 0) (Point.evaluate O (g 0) x))
      fun D hd => Exists.intro O (Exists.intro (g 0) (And.intro hx
        (Exists.intro D (And.intro ?_ (fun w hw => hd (Subtype.mk w hw))))))
  intro mem
  have cover : pointClosed X z <= D := closure_minimal (Set.singleton_subset_iff.mpr mem) D.isClosed
  have eq := (hd (y 0)).mp (cover (exception_inside X p v.val A z U maximal _ (hy.1 0)))
  change Point.evaluate O (g 0) (y 0).val = Point.evaluate O (g 0) x at eq
  rw [hy.2, ite_eq_left rfl, table.1] at eq
  exact one_ne_zero eq

/-- All sizes and all readers use one union. A cost comparison uses
the actual table of evaluations on its relative boundaries. -/
def bandObstruction (P : Nat -> Opens (TopCat.of (ComplexPoint X))) : Prop :=
  (forall n, boundaryRoom X p U (bandUnion X U P) le_sup_right n) /\
  Exists fun d => Exists fun a => realizesWords X p U b P s t d a /\
    (forall F : PeriodDomain X p -> Rat, forall i : Nat,
      forall word : Nat -> Bool, word i = true ->
      forall L, filteredBandRead X p U P s t word L ->
        L (d (i+1)) - L (d 0) -
          (F (bandPush X p U P (d (i+1))) - F (bandPush X p U P (d 0))) = 1) /\
    forall n : Nat, Exists fun L : Fin n -> Module.Dual Rat (bandHom X p U P) =>
      (forall j, filteredBandRead X p U P s t (fun i => decide (i = j.val)) (L j)) /\
      bandTable X p U P a L = 1 /\ bandPrice X p U P a L

/-- Intersect the requested neighborhood with the domain of the
section before allowing any representative. -/
def bandChart (N : Opens (TopCat.of (ComplexPoint X))) (O : X.left.Opens) :=
  Min.min N (Opens.mk (Point.overOpen (X := X) O) (Point.isOpen_overOpen O))

def recurringBands : Prop :=
  Membership.mem (outsideImage X p A) b /\ rationalPeriod X p v.val b = 1 /\
    (Exists fun O => Exists fun f => punctureAt X z x O f) /\
    forall O f, punctureAt X z x O f ->
      forall N : Opens (TopCat.of (ComplexPoint X)), Membership.mem N x ->
      forall E : Closeds X.left, Not (Membership.mem (E : Set X.left) z) ->
      forall R : Real, 0 < R ->
        Exists fun P => bandFamily X p U A x b O f (bandChart X N O) E R P /\
          bandObstruction X p s t U b P

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5500 in
include pair maximal in
theorem bands_at_full (full : fullGerm X A z U x)
    (below : Order.coheight z < dim X.left) :
    Exists fun c => recurringBands X p v s t U A z x c := by
  refine Exists.elim (observer_after_deletions X p v.val A z U maximal x full)
    fun c hc => Exists.intro c (And.intro hc.1 (And.intro hc.2.1
      (And.intro (puncture_of_full X p v U A z x maximal full below) ?_)))
  intro O f reg N hn E miss R hr
  refine Exists.elim (jointLift.bands X p U A z x c O f (bandChart X N O) E hc.2.2
    reg (And.intro hn reg.1) miss hr)
    fun P hP => Exists.intro P (And.intro hP ?_)
  refine Exists.elim (band_words X p U c P v s t pair maximal.2.2.1 hc.2.1
    (bandFamily.disjoint X p U A x c O f (bandChart X N O) E hP) hP.2.1)
    fun d hd => Exists.elim hd fun a ha => ?_
  exact And.intro (realizesWords.boundaries X p U c P s t d a ha)
    (Exists.intro d (Exists.intro a (And.intro ha (And.intro
      (realizesWords.missed_bit X p U c P s t d a ha)
      (realizesWords.price X p U c P s t d a ha)))))

/-- The bound can be chosen after the entire sequence of bands.
Only one regular section per observer needs to work. -/
def boundedBands : Prop :=
  forall y c, Membership.mem (outsideImage X p A) c -> rationalPeriod X p v.val c = 1 ->
    (Exists fun O => Exists fun f => punctureAt X z y O f) ->
    Exists fun O => Exists fun f => punctureAt X z y O f /\
      Exists fun N : Opens (TopCat.of (ComplexPoint X)) => Membership.mem N y /\
      Exists fun E : Closeds X.left => Not (Membership.mem (E : Set X.left) z) /\
      Exists fun R : Real => 0 < R /\
        forall P, bandFamily X p U A y c O f (bandChart X N O) E R P ->
          Exists fun n => Not (boundaryRoom X p U (bandUnion X U P) le_sup_right (n+1))

set_option maxHeartbeats 1600000 in
include pair maximal in
theorem support_from_annuli (below : Order.coheight z < dim X.left)
    (k : Nat) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v.val (patchPush X p A u) = 1)
    (bound : boundedBands X p v U A z) :
    Exists fun D : Closeds X.left =>
      D <= pointClosed X z /\ codimAtLeast X (k+1) D /\
      vanishesOff X p v.val (Max.max A D) /\
      Module.finrank Rat (outsideImage X p (Max.max A D)) <
        Module.finrank Rat (outsideImage X p A) /\
      (k+1 = p ->
        let x := patchPush X p A u
        Exists fun y : X.left => Membership.mem (D : Set X.left) y /\
          Exists fun h : Order.coheight y = p => Not (componentPeriod X p y h x = 0) /\
            scalarRepair X p x /\ patchSaving X p x) := by
  apply carrier_drop X p v.val A z U k hz maximal u unit
  intro y full
  refine Exists.elim (bands_at_full X p v s t U A z y pair maximal full below)
    fun c hc => Exists.elim (bound y c hc.1 hc.2.1 hc.2.2.1)
    fun O ho => Exists.elim ho fun f hf => Exists.elim hf.2 fun N hn =>
    Exists.elim hn.2 fun E he => Exists.elim he.2 fun R hr =>
    Exists.elim (hc.2.2.2 O f hf.1 N hn.1 E he.1 R hr.1) fun P hP =>
    Exists.elim (hr.2 P hP.1) fun n cap => cap (hP.2.1 (n+1))

def failedBands (k : Nat) : Prop :=
  stableBelow X p k A /\ cleanComponent X p k v.val A z /\
    (Exists fun W => thinCarrier X p v.val A z W) /\
    forall W, thinCarrier X p v.val A z W ->
      Not (boundedBands X p v W A z) /\
      Exists fun y => fullGerm X A z W y /\ Exists fun c => recurringBands X p v s t W A z y c

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5500 in
include pair in
theorem bands_of_failed_class (hp : 0 < p) (below : p < dim X.left)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val)) :
    Exists fun r => r < p /\ Exists fun D => Exists fun y =>
      failedBands X p v s t D y r := by
  refine Exists.elim (stalled_stratum X p hp v bad) fun r hr =>
    Exists.elim hr.2 fun D hd => Exists.elim hd.2 fun y hy =>
    Exists.elim hy.2 fun a ha => Exists.elim (LinearMap.mem_range.mp ha.1) fun u hu => ?_
  have stable : stableBelow X p r D := by
    by_contra no
    exact hd.1 ((drop_iff_unstable X p r D).mpr no)
  have one : rationalPeriod X p v.val (patchPush X p D u) = 1 :=
    (congrArg (rationalPeriod X p v.val) hu).trans ha.2.1
  refine Exists.intro r (And.intro hr.1 (Exists.intro D (Exists.intro y
    (And.intro stable (And.intro hy.1 (And.intro (thin_carrier X p v.val D y r hr.1 hy.1) ?_))))))
  have smaller : Order.coheight y < dim X.left := by
    rw [hy.1.2.1]
    exact ENat.natCast_lt_natCast.mpr (hr.1.trans below)
  intro W thin
  refine And.intro ?_ ?_
  next =>
    intro data
    refine Exists.elim (support_from_annuli X p v s t W D y pair thin.1 smaller r
      hy.1.2.1 u one data) fun C hc =>
      hd.1 (Exists.intro C (And.intro hc.2.1 hc.2.2.2.1))
  next =>
    refine Exists.elim (obstruction_at_point X p v r D y W hr.1 below hy.1 stable u one thin.1)
      fun w hw => Exists.intro w (And.intro hw.1 ?_)
    exact bands_at_full X p v s t W D y w pair thin.1 hw.1 smaller

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5500 in
/-- Failure forces unbounded relative boundary rank at a point of
every thin carrier of one stratum of the same filtered class. -/
theorem hodge_annular_obstruction (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun _ : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun s : FilteredSource Y q => Exists fun t : FilteredSource Y q =>
      filteredPair Y q w s t /\
        Exists fun r => r < q /\ Exists fun D => Exists fun y =>
          failedBands Y q w s t D y r := by
  by_contra no
  apply bad
  apply hodge_iff_interior.mpr
  intro Y i sm pr q pos below e b unit
  apply (patchSaving_iff Y q b).mpr
  intro lift
  let w : hodgeClasses Rat Y q := Subtype.mk (reducedBetti Y q pos e)
    ((reduced_image Y q pos _).mp (Exists.intro e rfl))
  have fail : Not (Membership.mem (algebraicCycleClassSpan Y q) w.val) := by
    intro alg
    exact one_ne_zero (unit.symm.trans ((algebraic_iff_lift_tests Y q w.val).mp alg b lift))
  refine Exists.elim w.property.1 fun s hs => Exists.elim w.property.2 fun t ht => ?_
  apply no
  exact Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro below (Exists.intro w
      (Exists.intro s (Exists.intro t (And.intro (And.intro hs ht)
        (bands_of_failed_class Y q w s t (And.intro hs ht) pos below fail)))))))))))

end
end LegendreTensor.Hodge
