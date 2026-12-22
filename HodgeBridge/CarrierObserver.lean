/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CarrierPowers

/-!
# A single normalized observer at all analytic scales
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (A : Closeds X.left) (z : X.left)

variable (U : Opens (TopCat.of (ComplexPoint X))) (maximal : maximalQuiet X p v A z U)
    (x : ComplexPoint X) (full : fullGerm X A z U x)

/-- Ambient homology supported in the quiet open together with the
part of N outside A. Representatives may depend on the neighborhood. -/
def nearImage (N : Opens (TopCat.of (ComplexPoint X))) :
    Submodule Rat (PeriodDomain X p) :=
  LinearMap.range (openHomologyMap (2*p)
    (show Max.max (Min.min N (outside X A)) U <= Top.top from le_top))

private theorem near_le {N M : Opens (TopCat.of (ComplexPoint X))} (h : N <= M) :
    nearImage X p A U N <= nearImage X p A U M := by
  let i : Max.max (Min.min N (outside X A)) U <= Max.max (Min.min M (outside X A)) U :=
    sup_le_sup (inf_le_inf h le_rfl) le_rfl
  intro b hb
  refine Exists.elim hb fun d hd => Exists.intro (openHomologyMap (2*p) i d) ?_
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) d).symm.trans hd

include maximal in
private theorem near_sub {N : Opens (TopCat.of (ComplexPoint X))} :
    nearImage X p A U N <= outsideImage X p A := by
  let i : Max.max (Min.min N (outside X A)) U <= outside X A := sup_le inf_le_right maximal.2.1
  intro b hb
  refine Exists.elim hb fun d hd => Exists.intro (openHomologyMap (2*p) i d) ?_
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) d).symm.trans hd

set_option maxHeartbeats 1400000 in
include maximal full in
private theorem near_unit (N : Opens (TopCat.of (ComplexPoint X))) (hn : Membership.mem N x) :
    Exists fun b => Membership.mem (nearImage X p A U N) b /\ rationalPeriod X p v b = 1 := by
  refine Exists.elim (full N hn Bot.bot (fun h => h)) fun y hy => ?_
  let W := Min.min N (outside X A)
  refine Exists.elim (exception_charge X p v A z U maximal y hy.2.1 W
    (And.intro hy.1 hy.2.1.1) inf_le_right) fun d hd => ?_
  let b : PeriodDomain X p := openHomologyMap (2*p) (show Max.max W U <= Top.top from le_top) d
  let a := rationalPeriod X p v b
  have ne : Not (a = 0) := hd
  refine Exists.intro (HSMul.hSMul (Inv.inv a) b) (And.intro
    (Submodule.smul_mem _ _ (show Membership.mem (nearImage X p A U N) b from
      Exists.intro d rfl)) ?_)
  exact (map_smul (rationalPeriod X p v) (Inv.inv a) b).trans
    ((smul_eq_mul (Inv.inv a) a).trans ((mul_comm _ _).trans
      ((div_eq_mul_inv a a).symm.trans (div_self ne))))

set_option maxHeartbeats 1700000 in
include maximal full in
/-- Take the least ambient rank before choosing a unit. Intersection
with any later neighborhood then preserves the entire chosen image. -/
theorem fixed_observer :
    Exists fun b => Membership.mem (outsideImage X p A) b /\ rationalPeriod X p v b = 1 /\
      forall N : Opens (TopCat.of (ComplexPoint X)), Membership.mem N x -> Membership.mem (nearImage X p A U N) b := by
  classical
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let d (N : Opens (TopCat.of (ComplexPoint X))) := Module.finrank Rat (nearImage X p A U N)
  have possible : Exists fun r : Nat => Exists fun N : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem N x /\ d N = r :=
    Exists.intro (d Top.top) (Exists.intro Top.top (And.intro trivial rfl))
  refine Exists.elim (Nat.find_spec possible) fun N hn =>
    Exists.elim (near_unit X p v A z U maximal x full N hn.1) fun b hb =>
    Exists.intro b (And.intro (near_sub X p v A z U maximal hb.1) (And.intro hb.2 ?_))
  intro M hm
  have le : d N <= d (Min.min N M) := by
    rw [hn.2]
    exact Nat.find_min' possible (Exists.intro (Min.min N M)
      (And.intro (And.intro hn.1 hm) rfl))
  have eq : nearImage X p A U (Min.min N M) = nearImage X p A U N :=
    Submodule.eq_of_le_of_finrank_le (near_le X p A U inf_le_left) le
  exact near_le X p A U inf_le_right (show Membership.mem (nearImage X p A U (Min.min N M)) b
    from eq.ge hb.1)

end
end LegendreTensor.Hodge
