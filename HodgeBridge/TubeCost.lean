/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TubeTransition

/-!
# Component cost and rank of a transition on a tube
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (D : Closeds X.left)
    (U V : Opens (TopCat.of (ComplexPoint X))) (t q : ContinuousMap V (ProbeSpace p))

set_option maxRecDepth 4200 in
set_option maxHeartbeats 1500000 in
include hp in
/-- A single algebraic level works for every transition and every lift.
The actual component and its rational multiplier can depend on the lift. -/
theorem tube_charges (depth : codimAtLeast X 1 D)
    (reach : outside X D <= Max.max V U) (tube : normalTube X p U V t)
    (reg : fromSections X V p q) (eps : Real) (slack : normalSlack X p U V t q eps) :
    Exists fun a : ProbeSpace p =>
      let Z := levelClosure X p V q a
      Norm.norm a < eps /\ codimAtLeast X p Z /\ codimAtLeast X (p+1) (Min.min D Z) /\
      forall F, transitionOnly p U V F -> forall d, Not (F d = 0) ->
        chargedCut X p D
          (openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top) d) Z := by
  refine Exists.elim (tube_level X p hp U V t q D depth reach tube reg eps slack) fun a ha =>
    Exists.intro a (And.intro ha.1 (And.intro ha.2.1 (And.intro ha.2.2.1 ?_)))
  intro F quiet d nz
  let Z := levelClosure X p V q a
  let x := openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top) d
  have no : Not (Membership.mem (outsideImage X p Z) x) := by
    intro off
    refine Exists.elim (match_from_union p hp U V d) fun b hb => ?_
    have zero := ha.2.2.2 b d hb off
    rw [zero] at hb
    exact nz (transitionOnly.zero p hp U V F quiet d hb)
  refine Exists.elim (detect_inside X p Z ha.2.1 x (fun h => no h.choose_spec))
    fun z hz => Exists.elim hz.2 fun h hit => ?_
  have out : Not (Membership.mem (D : Set X.left) z) := by
    intro inside
    have deep := ha.2.2.1 z (And.intro inside hz.1)
    rw [h] at deep
    exact (Nat.not_succ_le_self p) (ENat.natCast_le_natCast.mp deep)
  have price := price_component X p x z h hit
  exact And.intro no (And.intro ha.2.1 (And.intro ha.2.2.1 (Exists.intro z
    (And.intro hz.1 (And.intro out (Exists.intro h (And.intro hit (And.intro price.1
      (And.intro price.2 (scalarRepair.saving X p x price.2))))))))))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4500 in
include hp in
/-- On a product tube, adjoining the old exclusion to this one level
supports every ambient class whose restrictions to both patches vanish. -/
theorem product_support (depth : codimAtLeast X p D)
    (reach : outside X D <= Max.max V U)
    (B : TopCat.{0}) [PathConnectedSpace B] (basis : hasPatchBasis B)
    (e : Homeomorph V (Prod B (ProbeSpace p))) (normal : forall y, t y = (e y).2)
    (r : Real) (hr : 0 < r)
    (collar : forall y : V, Membership.mem U y.val <-> r < Norm.norm (t y))
    (reg : fromSections X V p q) (eps : Real) (slack : normalSlack X p U V t q eps) :
    Exists fun a : ProbeSpace p =>
      let Z := levelClosure X p V q a
      Norm.norm a < eps /\ codimAtLeast X p (Max.max D Z) /\
      forall v, transitionOnly p U V (onUnion X p U V v) ->
        Exists fun w : SupportedClass X (analyticSupport X (Max.max D Z)) (2*p) =>
          AlgebraicGeometry.ComplexPoint.forgetSupport Rat X
            (analyticSupport X (Max.max D Z)) (2*p) w = v := by
  have tube := product_tube X p U V t B basis e normal r hr collar
  refine Exists.elim (tube_charges X p hp D U V t q (weaken_depth X hp depth) reach tube reg
    eps slack) fun a ha => Exists.intro a
      (And.intro ha.1 (And.intro (depth_union X depth ha.2.1) ?_))
  intro v quiet
  let Z := levelClosure X p V q a
  apply (periods_off_iff X p v _).mp
  intro y out
  have lift := outsideImage_anti X p
    (show D <= Max.max D Z from le_sup_left) out
  refine Exists.elim (LinearMap.mem_range.mp lift) fun u hu => ?_
  let d := openHomologyMap (2*p) reach u
  have eq : openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top) d = y :=
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) reach le_top) u).symm.trans hu
  by_contra nz
  have hit : Not (onUnion X p U V v d = 0) :=
    fun h => nz ((congrArg (rationalPeriod X p v) eq.symm).trans h)
  have blocked := (ha.2.2.2 _ quiet d hit).1
  rw [eq] at blocked
  exact blocked (outsideImage_anti X p le_sup_right out)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4500 in
/-- One algebraic Hodge class with a unit period on an observer
surviving both earlier tests strictly reduces the remaining rank. -/
theorem silent_rank_drop (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (silent : silentObserver X p hp x) (unit : rationalPeriod X p v.val x = 1)
    (alg : Membership.mem (algebraicCycleClassSpan X p) v.val) :
    missingRank X p + 1 <= Module.finrank Rat (LinearMap.range (silentPeriods X p hp)) := by
  have dim := ambient_finite X p
  let S := silentPeriods X p hp
  let M := missingMap X p
  have lt : LinearMap.ker S < LinearMap.ker M := by
    apply lt_of_le_not_ge
    next =>
      intro w hw
      have zero := LinearMap.mem_ker.mp hw
      apply LinearMap.mem_ker.mpr
      change (algebraicCycleClassSpan X p).mkQ w.val = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      apply silent_algebraic X p hp
      intro a ha
      let z : silentSpan X p hp := Subtype.mk a (Submodule.subset_span ha)
      exact DFunLike.congr_fun zero z
    next =>
      intro back
      have mem : Membership.mem (LinearMap.ker M) v :=
        LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr alg)
      let y : silentSpan X p hp := Subtype.mk x (Submodule.subset_span silent)
      exact one_ne_zero (unit.symm.trans (DFunLike.congr_fun (LinearMap.mem_ker.mp (back mem)) y))
  have strict := Submodule.finrank_lt_finrank_of_lt lt
  have hs := LinearMap.finrank_range_add_finrank_ker S
  have hm := LinearMap.finrank_range_add_finrank_ker M
  change Module.finrank Rat (LinearMap.range M) + 1 <= Module.finrank Rat (LinearMap.range S)
  omega

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4500 in
theorem product_rank_drop (depth : codimAtLeast X p D)
    (reach : outside X D <= Max.max V U)
    (B : TopCat.{0}) [PathConnectedSpace B] (basis : hasPatchBasis B)
    (e : Homeomorph V (Prod B (ProbeSpace p))) (normal : forall y, t y = (e y).2)
    (r : Real) (hr : 0 < r)
    (collar : forall y : V, Membership.mem U y.val <-> r < Norm.norm (t y))
    (reg : fromSections X V p q) (eps : Real) (slack : normalSlack X p U V t q eps)
    (v : hodgeClasses Rat X p) (quiet : transitionOnly p U V (onUnion X p U V v.val))
    (x : PeriodDomain X p) (silent : silentObserver X p hp x)
    (unit : rationalPeriod X p v.val x = 1) :
    Membership.mem (algebraicCycleClassSpan X p) v.val /\
    scalarRepair X p x /\ patchSaving X p x /\
    missingRank X p + 1 <= Module.finrank Rat (LinearMap.range (silentPeriods X p hp)) := by
  refine Exists.elim (product_support X p hp D U V t q depth reach B basis e normal r hr
    collar reg eps slack) fun a ha => ?_
  let Z := Max.max D (levelClosure X p V q a)
  have support := ha.2.2 v.val quiet
  have alg := algebraic_of_closed_support X p v.val (Exists.intro Z (And.intro ha.2.1 support))
  have no : Not (representedIn (2*p) (outside X Z) Top.top x) :=
    fun h => one_ne_zero (unit.symm.trans ((supported_iff_off_periods X p Z v.val).mp
      support x h))
  refine Exists.elim (detect_inside X p Z ha.2.1 x no) fun z hz =>
    Exists.elim hz.2 fun h hit => ?_
  have pay := (price_component X p x z h hit).2
  exact And.intro alg (And.intro pay (And.intro (scalarRepair.saving X p x pay)
    (silent_rank_drop X p hp v x silent unit alg)))

/-- The geometric input for a specified observer. There is no imposed
nonzero exterior reading and no requirement to lift on the Zariski open. -/
def tubeFor (v : AmbientClass X (2*p)) (x : PeriodDomain X p) : Prop :=
  Exists fun A : Closeds X.left => codimAtLeast X 1 A /\
  Exists fun L : Opens (TopCat.of (ComplexPoint X)) =>
  Exists fun M : Opens (TopCat.of (ComplexPoint X)) =>
    outside X A <= Max.max M L /\ representedIn (2*p) (Max.max M L) Top.top x /\
    transitionOnly p L M (onUnion X p L M v) /\
    Exists fun g : ContinuousMap M (ProbeSpace p) => normalTube X p L M g /\
    Exists fun f : ContinuousMap M (ProbeSpace p) => fromSections X M p f /\
    Exists fun eps => normalSlack X p L M g f eps

set_option maxHeartbeats 1400000 in
include hp in
theorem tubeFor.saving (v : AmbientClass X (2*p)) (x : PeriodDomain X p)
    (one : rationalPeriod X p v x = 1) (data : tubeFor X p v x) :
    scalarRepair X p x /\ patchSaving X p x := by
  refine Exists.elim data fun A ha => Exists.elim ha.2 fun L hl =>
    Exists.elim hl fun M hm => Exists.elim hm.2.1 fun i hi => Exists.elim hi fun d hd =>
    Exists.elim hm.2.2.2 fun g hg => Exists.elim hg.2 fun f hf =>
    Exists.elim hf.2 fun eps he => ?_
  refine Exists.elim (tube_charges X p hp A L M g f ha.1 hm.1 hg.1 hf.1 eps he) fun a h => ?_
  have nz : Not (onUnion X p L M v d = 0) := by
    intro zero
    exact one_ne_zero (one.symm.trans ((congrArg (rationalPeriod X p v) hd.symm).trans zero))
  have cut : chargedCut X p A x (levelClosure X p M f a) := by
    rw [<- hd]
    exact h.2.2.2 _ hm.2.2.1 d nz
  refine Exists.elim cut.2.2.2 fun z hz => Exists.elim hz.2.2 fun k hk => hk.2.2

theorem hodge_of_tubes (supply :
    forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
      (k : Nat) (hk : 0 < k), k < dim Y.left ->
      forall (d : Hypercohomology Y (reducedForms Y k) ((2*k : Nat) - (1 : Int)))
        (x : PeriodDomain Y k), silentObserver Y k hk x ->
        rationalPeriod Y k (reducedBetti Y k hk d) x = 1 ->
          tubeFor Y k (reducedBetti Y k hk d) x) :
    HodgeConjecture := by
  apply hodge_iff_silent.mpr
  intro Y _ _ _ k hk inside d x hx one
  exact (tubeFor.saving Y k hk _ x one (supply Y k hk inside d x hx one)).2

end
end LegendreTensor.Hodge
