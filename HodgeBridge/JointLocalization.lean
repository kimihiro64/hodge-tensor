/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CarrierDescent

/-!
# One observer over simultaneous shrinkings and algebraic deletions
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

/-- A patch contains the part of a neighborhood left after a
Zariski closed deletion missing the generic point of the stratum.
The center itself may be deleted. -/
def genericPatch (W : Opens (TopCat.of (ComplexPoint X))) : Prop :=
  Exists fun N : Opens (TopCat.of (ComplexPoint X)) => Membership.mem N x /\
    Exists fun D : Closeds X.left => Not (Membership.mem (D : Set X.left) z) /\
      Min.min N (outside X D) <= W

theorem genericPatch.neighborhood {N : Opens (TopCat.of (ComplexPoint X))}
    (hn : Membership.mem N x) : genericPatch X z x N :=
  Exists.intro N (And.intro hn (Exists.intro Bot.bot (And.intro (fun h => h) inf_le_left)))

theorem genericPatch.inter {P Q : Opens (TopCat.of (ComplexPoint X))}
    (a : genericPatch X z x P) (b : genericPatch X z x Q) :
    genericPatch X z x (Min.min P Q) := by
  refine Exists.elim a fun M hm => Exists.elim hm.2 fun C hc =>
    Exists.elim b fun N hn => Exists.elim hn.2 fun D hd =>
    Exists.intro (Min.min M N) (And.intro (And.intro hm.1 hn.1)
      (Exists.intro (Max.max C D) (And.intro (fun h => Or.elim h hc.1 hd.1) ?_)))
  exact le_inf ((inf_le_inf inf_le_left (outside_le X le_sup_left)).trans hc.2)
    ((inf_le_inf inf_le_right (outside_le X le_sup_right)).trans hd.2)

include full in
theorem genericPatch.hit {W : Opens (TopCat.of (ComplexPoint X))} (patch : genericPatch X z x W) :
    Exists fun y => Membership.mem W y /\ Membership.mem (exceptionSet X A U) y := by
  refine Exists.elim patch fun N hn => Exists.elim hn.2 fun D hd =>
    Exists.elim (full N hn.1 D hd.1) fun y hy =>
    Exists.intro y (And.intro (hd.2 (And.intro hy.1 (And.intro trivial hy.2.2))) hy.2.1)

private theorem patch_mono {N M : Opens (TopCat.of (ComplexPoint X))} (h : N <= M) :
    nearImage X p A U N <= nearImage X p A U M := by
  let i : Max.max (Min.min N (outside X A)) U <= Max.max (Min.min M (outside X A)) U :=
    sup_le_sup (inf_le_inf h le_rfl) le_rfl
  intro b hb
  refine Exists.elim hb fun d hd => Exists.intro (openHomologyMap (2*p) i d) ?_
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) d).symm.trans hd

include maximal in
private theorem patch_sub {N : Opens (TopCat.of (ComplexPoint X))} :
    nearImage X p A U N <= outsideImage X p A := by
  let i : Max.max (Min.min N (outside X A)) U <= outside X A := sup_le inf_le_right maximal.2.1
  intro b hb
  refine Exists.elim hb fun d hd => Exists.intro (openHomologyMap (2*p) i d) ?_
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) d).symm.trans hd

set_option maxHeartbeats 1400000 in
include maximal full in
private theorem patch_unit (N : Opens (TopCat.of (ComplexPoint X))) (hn : genericPatch X z x N) :
    Exists fun b => Membership.mem (nearImage X p A U N) b /\ rationalPeriod X p v b = 1 := by
  refine Exists.elim (genericPatch.hit X A z U x full hn) fun y hy => ?_
  let W := Min.min N (outside X A)
  refine Exists.elim (exception_charge X p v A z U maximal y hy.2 W
    (And.intro hy.1 hy.2.1) inf_le_right) fun d hd => ?_
  let b : PeriodDomain X p := openHomologyMap (2*p) (show Max.max W U <= Top.top from le_top) d
  let a := rationalPeriod X p v b
  have ne : Not (a = 0) := hd
  refine Exists.intro (HSMul.hSMul (Inv.inv a) b) (And.intro
    (Submodule.smul_mem _ _ (show Membership.mem (nearImage X p A U N) b from
      Exists.intro d rfl)) ?_)
  exact (map_smul (rationalPeriod X p v) (Inv.inv a) b).trans
    ((smul_eq_mul (Inv.inv a) a).trans ((mul_comm _ _).trans
      ((div_eq_mul_inv a a).symm.trans (div_self ne))))

/-- Keep U intact. Only the new part of the representative is
required to avoid the chosen deletion. -/
def jointLift (b : PeriodDomain X p) : Prop :=
  forall W, genericPatch X z x W -> Membership.mem (nearImage X p A U W) b

set_option maxHeartbeats 1700000 in
include maximal full in
/-- Minimize over neighborhoods and deletions together before
normalizing the observer. The entire minimizing image survives. -/
theorem observer_after_deletions :
    Exists fun b => Membership.mem (outsideImage X p A) b /\ rationalPeriod X p v b = 1 /\
      jointLift X p A z U x b := by
  classical
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let d (N : Opens (TopCat.of (ComplexPoint X))) := Module.finrank Rat (nearImage X p A U N)
  have possible : Exists fun r : Nat => Exists fun N : Opens (TopCat.of (ComplexPoint X)) =>
      genericPatch X z x N /\ d N = r :=
    Exists.intro (d Top.top) (Exists.intro Top.top
      (And.intro (genericPatch.neighborhood X z x trivial) rfl))
  refine Exists.elim (Nat.find_spec possible) fun N hn =>
    Exists.elim (patch_unit X p v A z U maximal x full N hn.1) fun b hb =>
    Exists.intro b (And.intro (patch_sub X p v A z U maximal hb.1) (And.intro hb.2 ?_))
  intro M hm
  have le : d N <= d (Min.min N M) := by
    rw [hn.2]
    exact Nat.find_min' possible (Exists.intro (Min.min N M)
      (And.intro (genericPatch.inter X z x hn.1 hm) rfl))
  have eq : nearImage X p A U (Min.min N M) = nearImage X p A U N :=
    Submodule.eq_of_le_of_finrank_le (patch_mono X p A U inf_le_left) le
  exact patch_mono X p A U inf_le_right (show Membership.mem (nearImage X p A U (Min.min N M)) b
    from eq.ge hb.1)

end
end LegendreTensor.Hodge
