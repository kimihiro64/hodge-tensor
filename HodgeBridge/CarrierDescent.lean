/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CarrierObserver

/-!
# Where a failure must pay the local and arithmetic costs together
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : hodgeClasses Rat X p) (k : Nat) (A : Closeds X.left) (z : X.left)

variable (U : Opens (TopCat.of (ComplexPoint X))) (x : ComplexPoint X)

/-- Rank and reconstruction prices use the same exceptional set and
one common analytic point. The functions can be chosen afterwards. -/
def carrierPrices : Prop :=
  (forall (O : X.left.Opens) (V : Opens (TopCat.of (ComplexPoint X))),
    (forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val) ->
    Membership.mem V x ->
    forall (N : Opens (TopCat.of (ComplexPoint X))), Membership.mem N x ->
    forall (n : Nat) (s : Fin n -> LocalSection X O),
      let R := Module.finrank Complex (rowSpan X O V s (stratumRows X z V))
      rowCode X O V s (localRows X A U V N) R /\
        forall m, rowCode X O V s (localRows X A U V N) m -> R <= m) /\
  Exists fun O : X.left.Opens => IsAffineOpen O /\
  Exists fun V : Opens (TopCat.of (ComplexPoint X)) =>
    (forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val) /\ Membership.mem V x /\
    forall n : Nat, Exists fun s : Fin n -> LocalSection X O =>
      anchorTable X O V A U x n s /\
      (forall d : Nat, 0 < d -> forall N : Opens (TopCat.of (ComplexPoint X)),
        Membership.mem N x ->
        rowCode X O V (fun i => s i ^ d) (localRows X A U V N) n /\
          forall m, rowCode X O V (fun i => s i ^ d) (localRows X A U V N) m -> n <= m) /\
      forall B : Real, 0 < B -> Exists fun N : Opens (TopCat.of (ComplexPoint X)) =>
        Membership.mem N x /\
          (forall y : V, Membership.mem N y.val -> forall i,
            Norm.norm (Point.evaluate O (s i) y.val) < 1 / B) /\
          momentCost X A U O V s N B

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4500 in
theorem carrier_prices (maximal : maximalQuiet X p v.val A z U)
    (full : fullGerm X A z U x) (below : Order.coheight z < dim X.left) :
    carrierPrices X A z U x := by
  refine And.intro (fun O V sub hx N hn _ s =>
    local_price X p v.val A z U maximal x full O V sub hx N hn s) ?_
  have bas := X.left.isBasis_affineOpens
  unfold Opens.IsBasis at bas
  refine Exists.elim (bas.exists_subset_of_mem_open
    (Set.mem_univ (Point.underlying (X := X) x)) isOpen_univ) fun S hs =>
    Exists.elim hs.1 fun O ho => ?_
  let V : Opens (TopCat.of (ComplexPoint X)) :=
    Opens.mk (Point.overOpen (X := X) O) (Point.isOpen_overOpen O)
  have sub (y : V) : Membership.mem (Point.overOpen (X := X) O) y.val := y.property
  have hx : Membership.mem V x := by
    change Membership.mem (O : Set X.left) (Point.underlying (X := X) x)
    rw [ho.2]
    exact hs.2.1
  refine Exists.intro O (And.intro ho.1 (Exists.intro V
    (And.intro sub (And.intro hx ?_))))
  intro n
  refine Exists.elim (anchor_products X O V sub A z U x full hx below ho.1 n)
    fun s table => Exists.intro s (And.intro table (And.intro ?_ ?_))
  next => exact power_price X p v.val A z U maximal x full O V sub hx s table
  next => exact inverse_price X A U x O V sub hx s table

/-- A single rational observer works on all shrinking neighborhoods.
The arithmetic tests and all deeper lift tests use that very observer. -/
def localizedObserver (b : PeriodDomain X p) : Prop :=
  rationalPeriod X p v.val b = 1 /\
    (forall N : Opens (TopCat.of (ComplexPoint X)), Membership.mem N x ->
      Membership.mem (nearImage X p A U N) b) /\
    stratumPrices X p v b /\ Exists fun c => survives X p k v A z c b

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4500 in
theorem obstruction_at_point (lt : k < p) (below : p < dim X.left)
    (clean : cleanComponent X p k v.val A z)
    (stable : stableBelow X p k A)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v.val (patchPush X p A u) = 1)
    (maximal : maximalQuiet X p v.val A z U) :
    Exists fun y : ComplexPoint X => fullGerm X A z U y /\ carrierPrices X A z U y /\
      Exists fun b => localizedObserver X p v k A z U y b := by
  have somePoint : Exists fun y => fullGerm X A z U y := by
    by_contra! small
    refine Exists.elim (carrier_drop X p v.val A z U k clean.2.1 maximal u unit small)
      fun D hd => ?_
    exact (drop_iff_unstable X p k A).mp (Exists.intro D (And.intro hd.2.1 hd.2.2.2.1)) stable
  refine Exists.elim somePoint fun y hy =>
    Exists.elim (fixed_observer X p v.val A z U maximal y hy) fun b hb => ?_
  have depth : Order.coheight z < dim X.left := by
    rw [clean.2.1]
    exact ENat.natCast_lt_natCast.mpr (lt.trans below)
  have lift := lifts_of_stableBelow X p k lt stable b hb.1
  have pos := lt_of_le_of_lt (Nat.zero_le k) lt
  exact Exists.intro y (And.intro hy (And.intro
    (carrier_prices X p v A z U y maximal hy depth) (Exists.intro b
      (And.intro hb.2.1 (And.intro hb.2.2 (And.intro
        (price_stratum X p pos v b lift hb.2.1)
        (stable_reading X p k v stable clean b hb.1 hb.2.1)))))))

/-- One geometric exception exists without postulating a cover
or a motion. Each choice of minimal carrier has its own common
point and a normalized observer at that point. -/
def forcedCarrier : Prop :=
  cleanComponent X p k v.val A z /\
    (Exists fun W => thinCarrier X p v.val A z W) /\
    forall W, thinCarrier X p v.val A z W ->
      Exists fun y => fullGerm X A z W y /\ carrierPrices X A z W y /\
        Exists fun b => localizedObserver X p v k A z W y b

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4500 in
theorem carrier_of_failed_class (pos : 0 < p) (below : p < dim X.left)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val)) :
    Exists fun r => r < p /\ Exists fun D => Exists fun y =>
      forcedCarrier X p v r D y := by
  refine Exists.elim (stalled_stratum X p pos v bad) fun r hr =>
    Exists.elim hr.2 fun D hd => Exists.elim hd.2 fun y hy =>
    Exists.elim hy.2 fun a ha => Exists.elim (LinearMap.mem_range.mp ha.1) fun u hu => ?_
  have stable : stableBelow X p r D := by
    by_contra no
    exact hd.1 ((drop_iff_unstable X p r D).mpr no)
  have one : rationalPeriod X p v.val (patchPush X p D u) = 1 :=
    (congrArg (rationalPeriod X p v.val) hu).trans ha.2.1
  refine Exists.intro r (And.intro hr.1 (Exists.intro D (Exists.intro y
    (And.intro hy.1 (And.intro (thin_carrier X p v.val D y r hr.1 hy.1) ?_)))))
  intro W thin
  exact obstruction_at_point X p v r D y W hr.1 below hy.1 stable u one thin.1

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5500 in
/-- Full-domain implication with no geometric input. A failure of
the pinned conjecture forces the simultaneous obstruction above
on actual filtered data in strictly intermediate codimension. -/
theorem hodge_failure_at_point (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => 0 < q /\ q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun s : FilteredSource Y q => Exists fun t : FilteredSource Y q =>
      filteredPair Y q w s t /\
        Exists fun r => r < q /\ Exists fun D => Exists fun y =>
          forcedCarrier Y q w r D y := by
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
    (Exists.intro q (And.intro pos (And.intro below (Exists.intro w
      (Exists.intro s (Exists.intro t (And.intro (And.intro hs ht)
        (carrier_of_failed_class Y q w pos below fail)))))))))))

end
end LegendreTensor.Hodge
