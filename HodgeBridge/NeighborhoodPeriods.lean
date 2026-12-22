/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ConiveauPeriods
import LocalPurity

/-!
# Gluing the local zeros modulo a boundary functional
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

variable (p k : Nat)

set_option maxHeartbeats 1200000 in
/-- For a fixed exclusion it suffices to recover the readings on any
one neighborhood of the residual smooth piece from their boundaries. -/
theorem neighborhood_iff (v : AmbientClass X (2*p)) (hp : 0 < p)
    {A : Closeds X.left} {z : X.left}
    {c : RelativeCohomology Rat (stratumPair X A z) (2*p)}
    (read : stratumReading X p v A z c)
    {V : Opens (TopCat.of (ComplexPoint X))} (hv : V <= outside X A)
    (cover : outside X A <= Max.max V (away X A z)) :
    correctedOn (away_le X A z) hv p hp c <-> vanishesOff X p v A := by
  rw [correctedOn_iff _ _ cover]
  constructor
  next =>
    intro h x hx
    refine Exists.elim (LinearMap.mem_range.mp hx) fun d hd => ?_
    have eq : patchPush X p A d = x := hd
    rw [<- eq]
    exact (read d).symm.trans (h d)
  next =>
    intro h d
    exact (read d).trans (h _ (Exists.intro d rfl))

/-- The local data are tested after actual restriction to each refinement. -/
def refinedZeros (A : Closeds X.left) (z : X.left)
    (c : RelativeCohomology Rat (stratumPair X A z) (2*p)) : Prop :=
  forall D, codimAtLeast X (k+1) D ->
    localZeros X p (Max.max A D) z (relativeCohomologyMap Rat (2*p)
      (stratumMap X (show A <= Max.max A D from le_sup_left) z) c)

theorem refined_zeros (v : AmbientClass X (2*p)) {A : Closeds X.left} {z : X.left}
    (lt : k < p) (clean : cleanComponent X p k v A z)
    (c : RelativeCohomology Rat (stratumPair X A z) (2*p)) : refinedZeros X p k A z c :=
  fun _ hd => local_zeros X p k v lt (clean_deeper X p k v clean hd) _

/-- Use one neighborhood, one deeper exclusion and a single functional of
degree one less on the refined complement. -/
def gluesAfter (hp : 0 < p) (A : Closeds X.left) (z : X.left)
    (c : RelativeCohomology Rat (stratumPair X A z) (2*p)) : Prop :=
  Exists fun D => codimAtLeast X (k+1) D /\
    Exists fun V : Opens (TopCat.of (ComplexPoint X)) =>
    Exists fun hv : V <= outside X (Max.max A D) =>
      outside X (Max.max A D) <= Max.max V (away X (Max.max A D) z) /\
      correctedOn (away_le X (Max.max A D) z) hv p hp
        (relativeCohomologyMap Rat (2*p)
          (stratumMap X (show A <= Max.max A D from le_sup_left) z) c)

theorem gluesAfter_iff (v : AmbientClass X (2*p)) {A : Closeds X.left} {z : X.left}
    (hp : 0 < p) {c : RelativeCohomology Rat (stratumPair X A z) (2*p)}
    (read : stratumReading X p v A z c) :
    gluesAfter X p k hp A z c <->
      Exists fun D => codimAtLeast X (k+1) D /\ vanishesOff X p v (Max.max A D) := by
  constructor
  next =>
    intro h
    refine Exists.elim h fun D hd => Exists.elim hd.2 fun V hv => Exists.elim hv fun le hh =>
      Exists.intro D (And.intro hd.1 ?_)
    exact (neighborhood_iff X p v hp (stratum_refine X p v le_sup_left read)
      le hh.1).mp hh.2
  next =>
    intro h
    refine Exists.elim h fun D hd => Exists.intro D (And.intro hd.1
      (Exists.intro (outside X (Max.max A D))
        (Exists.intro le_rfl (And.intro le_sup_left ?_))))
    exact (neighborhood_iff X p v hp (stratum_refine X p v le_sup_left read)
      le_rfl le_sup_left).mpr hd.2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- A lift with unit period yields a neighborhood class with zero
boundary in the full complement. It defeats all boundary functionals
simultaneously, even if chosen after seeing the neighborhood. -/
theorem unit_cut (v : AmbientClass X (2*p)) (hp : 0 < p)
    {A : Closeds X.left} {z : X.left}
    {c : RelativeCohomology Rat (stratumPair X A z) (2*p)}
    (read : stratumReading X p v A z c)
    (x : PeriodDomain X p) (mem : Membership.mem (outsideImage X p A) x)
    (one : rationalPeriod X p v x = 1)
    {V : Opens (TopCat.of (ComplexPoint X))} (hv : V <= outside X A)
    (cover : outside X A <= Max.max V (away X A z)) :
    Exists fun a : RelativeHomology Rat (cutPair V (away X A z)) (2*p) =>
      lowerBoundary (stratumPair X A z) p hp
        (relativeHomologyMap Rat (2*p) (cutMap (away_le X A z) hv) a) = 0 /\
      relativeCohomologyEquivDualHomology Rat (cutPair V (away X A z)) (2*p)
        (relativeCohomologyMap Rat (2*p) (cutMap (away_le X A z) hv) c) a = 1 := by
  refine Exists.elim (LinearMap.mem_range.mp mem) fun d hd => ?_
  refine Exists.elim (project_cut (away_le X A z) hv cover (2*p) d) fun a ha =>
    Exists.intro a ?_
  have id : openHomologyMap (2*p) (cover.trans (sup_le hv (away_le X A z))) = LinearMap.id := by
    unfold openHomologyMap homologyMap
    rw [show homOfLE (cover.trans (sup_le hv (away_le X A z))) =
      CategoryStruct.id _ from rfl, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, ModuleCat.hom_id]
  rw [id] at ha
  have eq : relativeHomologyMap Rat (2*p) (cutMap (away_le X A z) hv) a =
      (relativeHomologyProjection Rat (stratumPair X A z) (2*p)).hom d := ha
  refine And.intro ((lowerBoundary_zero_iff (stratumPair X A z) p hp _).mpr
    (Exists.intro d eq.symm)) ?_
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  refine (congrArg (relativeCohomologyEquivDualHomology Rat (stratumPair X A z) (2*p) c)
    eq).trans ?_
  exact (read d).trans ((congrArg (rationalPeriod X p v) hd).trans one)

/-- Test all neighborhoods on the same period used in the arithmetic comparison. -/
def neighborhoodUnits (hp : 0 < p) (A : Closeds X.left) (z : X.left)
    (c : RelativeCohomology Rat (stratumPair X A z) (2*p)) : Prop :=
  forall D, codimAtLeast X (k+1) D ->
    let B := Max.max A D
    let f := stratumMap X (show A <= B from le_sup_left) z
    forall V : Opens (TopCat.of (ComplexPoint X)), forall hv : V <= outside X B,
      outside X B <= Max.max V (away X B z) ->
      Exists fun a : RelativeHomology Rat (cutPair V (away X B z)) (2*p) =>
        lowerBoundary (stratumPair X B z) p hp
          (relativeHomologyMap Rat (2*p) (cutMap (away_le X B z) hv) a) = 0 /\
        relativeCohomologyEquivDualHomology Rat (cutPair V (away X B z)) (2*p)
          (relativeCohomologyMap Rat (2*p) (cutMap (away_le X B z) hv)
            (relativeCohomologyMap Rat (2*p) f c)) a = 1

theorem neighborhood_obstruction (hp : 0 < p) (v : hodgeClasses Rat X p)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val)) :
    Exists fun r => r < p /\
    Exists fun A => Exists fun z => cleanComponent X p r v.val A z /\
    Exists fun x => rationalPeriod X p v.val x = 1 /\ stratumPrices X p v x /\
    Exists fun c => stratumReading X p v.val A z c /\ refinedZeros X p r A z c /\
      neighborhoodUnits X p r hp A z c := by
  refine Exists.elim (stalled_stratum X p hp v bad) fun r hr => Exists.elim hr.2 fun A ha =>
    Exists.elim ha.2 fun z hz => Exists.elim hz.2 fun x hx =>
      Exists.elim hx.2.2.2 fun c hc => ?_
  refine Exists.intro r (And.intro hr.1 (Exists.intro A (Exists.intro z (And.intro hz.1
    (Exists.intro x (And.intro hx.2.1 (And.intro hx.2.2.1 (Exists.intro c
      (And.intro hc.1 (And.intro (refined_zeros X p r v.val hr.1 hz.1 c) ?_))))))))))
  intro D hd B f V hv cover
  refine Exists.elim (hc.2 D hd).1 fun d h => ?_
  exact unit_cut X p v.val hp (stratum_refine X p v.val le_sup_left hc.1)
    x (Exists.intro d h.1) hx.2.1 hv cover

set_option maxRecDepth 3400 in
set_option maxHeartbeats 1800000 in
/-- The two filtered representatives must make the cofinal local zeros
glue modulo a single boundary functional after some deeper exclusion. -/
theorem hodge_iff_neighborhood_gluing :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (hq : 0 < q) (v : AmbientClass Y (2*q)) (s t : FilteredSource Y q),
        filteredToDeRhamCohomology Y q (2*q : Nat) s =
          fieldToDeRhamCohomologyLinear Rat Y (2*q) v ->
        filteredToDeRhamCohomology Y q (2*q : Nat) t =
          deRhamConj Y (2*q : Nat) (fieldToDeRhamCohomologyLinear Rat Y (2*q) v) ->
        forall r, r < q -> forall A z, cleanComponent Y q r v A z ->
        forall c, stratumReading Y q v A z c -> refinedZeros Y q r A z c ->
          gluesAfter Y q r hq A z c := by
  constructor
  next =>
    intro h Y _ _ _ q hq v s t hs ht r lt A z _ c read _
    have alg : Membership.mem (algebraicCycleClassSpan Y q) v :=
      h Y q (And.intro (Exists.intro s hs) (Exists.intro t ht))
    apply (gluesAfter_iff Y q r v hq read).mpr
    refine Exists.elim ((hasDepth_iff_algebraic Y q v).mpr alg) fun D hd =>
      Exists.intro D (And.intro (weaken_depth Y lt hd.1) ?_)
    exact fun x hx => hd.2 x (outsideImage_anti Y q le_sup_right hx)
  next =>
    intro glue
    apply hodge_iff_deeper_drop.mpr
    intro Y _ _ _ q v s t hs ht r lt A z clean c read u one
    have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) lt
    have zeros := refined_zeros Y q r v lt clean c
    have h := glue Y q hq v s t hs ht r lt A z clean c read zeros
    refine Exists.elim ((gluesAfter_iff Y q r v hq read).mp h) fun D hd => ?_
    apply (drop_iff_unstable Y q r A).mpr
    intro stable
    have mem := stable D hd.1 (show Membership.mem (outsideImage Y q A) (patchPush Y q A u)
      from Exists.intro u rfl)
    exact one_ne_zero (one.symm.trans ((read u).trans (hd.2 _ mem)))

end
end LegendreTensor.Hodge
