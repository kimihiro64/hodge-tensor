/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import SliceSupport

/-!
# A sharp linear cost on every interior level of a surviving unit
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

section Cost

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (k : Nat) (A : Closeds X.left) (z : X.left)
    (v : AmbientClass X (2*p)) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)
    (U V : Opens (TopCat.of (ComplexPoint X))) (reach : outside X A <= Max.max V U)
    (quiet : forall x, onUnion X p U V v
      (openHomologyMap (2*p) (show U <= Max.max V U from le_sup_right) x) = 0)
    (t : ContinuousMap V Complex) (w : ContinuousMap V Real)
    (move : ContinuousMap (Prod V Complex) V) (r : Real) (collar : diskCollar U V t w move r)
    (mark : forall y : V, w y = 0 ->
      Membership.mem (pointClosed X z : Set X.left) (Point.underlying (X := X) y.val))
    (O : X.left.Opens) (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)
    (a : Complex) (small : Norm.norm a < r) {n : Nat} (s : Fin n -> LocalSection X O)

set_option maxHeartbeats 1600000 in
include hp hz unit reach quiet collar mark inside small in
/-- On a stabilized unit every interior level realizes exactly
the whole span, with one common decoder for that level. -/
theorem level_price (stable : stableBelow X p k A) :
    let M := Module.finrank Complex (rowSpan X O V s {y | w y = 0})
    rowCode X O V s (markedLevel X V t w a) M /\
      forall m, rowCode X O V s (markedLevel X V t w a) m -> M <= m := by
  let S := markedLevel X V t w a
  let T := {y : V | w y = 0}
  have lower (m : Nat) (code : rowCode X O V s S m) :
      Module.finrank Complex (rowSpan X O V s T) <= m := by
    apply le_of_not_gt
    intro cheap
    refine Exists.elim (level_drop X p hp k A z v hz u unit U V reach quiet t w move r
      collar mark O inside a small s m code cheap) fun D hd => ?_
    exact (drop_iff_unstable X p k A).mp (Exists.intro D (And.intro hd.2.1 hd.2.2.2.1)) stable
  refine And.intro ?_ lower
  have sub : S <= T := fun _ h => h.1
  have le : rowSpan X O V s S <= rowSpan X O V s T :=
    Submodule.span_mono (Set.image_mono sub)
  have eq := Submodule.eq_of_le_of_finrank_le le (lower _ (row_attained X O V s S))
  have ok := row_attained X O V s S
  rw [eq] at ok
  exact ok

end Cost

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (k : Nat) (A : Closeds X.left) (z : X.left)
    (v : AmbientClass X (2*p))

/-- A single interior level where a shared decoder uses fewer
coordinates than the full set of marked evaluations. -/
def sliceSystem : Prop :=
  Exists fun U : Opens (TopCat.of (ComplexPoint X)) =>
  Exists fun V : Opens (TopCat.of (ComplexPoint X)) =>
    outside X A <= Max.max V U /\
    (forall x, onUnion X p U V v
      (openHomologyMap (2*p) (show U <= Max.max V U from le_sup_right) x) = 0) /\
    Exists fun t : ContinuousMap V Complex =>
    Exists fun w : ContinuousMap V Real =>
    Exists fun move : ContinuousMap (Prod V Complex) V =>
    Exists fun r : Real => diskCollar U V t w move r /\
      (forall y : V, w y = 0 ->
        Membership.mem (pointClosed X z : Set X.left) (Point.underlying (X := X) y.val)) /\
      Exists fun O : X.left.Opens =>
        (forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val) /\
        Exists fun a : Complex => Norm.norm a < r /\
        Exists fun n : Nat => Exists fun s : Fin n -> LocalSection X O =>
        Exists fun m : Nat => rowCode X O V s (markedLevel X V t w a) m /\
          m < Module.finrank Complex (rowSpan X O V s {y | w y = 0})

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4500 in
include hp in
theorem slice_unstable (hz : Order.coheight z = k) (u : PatchCycles X p A)
    (unit : rationalPeriod X p v (patchPush X p A u) = 1) (data : sliceSystem X p A z v) :
    Not (stableBelow X p k A) := by
  intro stable
  refine Exists.elim data fun U hu => Exists.elim hu fun V hv =>
    Exists.elim hv.2.2 fun t ht => Exists.elim ht fun w hw =>
    Exists.elim hw fun move hm => Exists.elim hm fun r hr =>
    Exists.elim hr.2.2 fun O hO => Exists.elim hO.2 fun a ha =>
    Exists.elim ha.2 fun n hn => Exists.elim hn fun s hs => Exists.elim hs fun m hm => ?_
  have price := level_price X p hp k A z v hz u unit U V hv.1 hv.2.1 t w move r
    hr.1 hr.2.1 O hO.1 a ha.1 s stable
  exact (not_lt_of_ge (price.2 m hm.1)) hm.2

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4500 in
/-- The shared decoder, quotient and convex constructions may
be chosen separately on the actual remaining units. -/
theorem hodge_of_slices (supply :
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
          stableBelow Y q k A -> circleSystem Y q A z v \/ ratioSystem Y q A z v \/
            sliceSystem Y q A z v) :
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
      apply (drop_iff_unstable Y q r B).mpr
      exact Or.elim data (ratio_unstable Y q pos r B y a clean.2.1 u one)
        (slice_unstable Y q pos r B y a clean.2.1 u one)
  next => exact (drop_iff_unstable Y q r B).mpr stable

end
end LegendreTensor.Hodge
