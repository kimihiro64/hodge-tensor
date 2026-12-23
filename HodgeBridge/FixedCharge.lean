/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CutImage

/-!
# A single observer for all neighborhoods and all cuts
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (A : Closeds X.left) (z : X.left)

variable (F : Set (PatchOpen X)) (fam : quietFamily X p v A z F)

/-- Choose the old member after the neighborhood and before
the deletion. Each deletion may need a new representative. -/
def familyImage (N : PatchOpen X) : Submodule Rat (PeriodDomain X p) where
  carrier := {b | Exists fun W => Membership.mem F W /\
    Membership.mem (allCuts X p A z (Max.max W N)) b}
  zero_mem' := Exists.intro _ (And.intro fam.1 (Submodule.zero_mem _))
  add_mem' := by
    intro b c hb hc
    refine Exists.elim hb fun W hw => Exists.elim hc fun V hv =>
      Exists.elim (fam.2.2 W hw.1 V hv.1) fun T ht =>
      Exists.intro T (And.intro ht.1 (Submodule.add_mem _ ?_ ?_))
    next => exact allCuts_mono X p A z (sup_le_sup ht.2.1 (le_refl N)) hw.2
    next => exact allCuts_mono X p A z (sup_le_sup ht.2.2 (le_refl N)) hv.2
  smul_mem' := by
    intro a b hb
    refine Exists.elim hb fun W hw =>
      Exists.intro W (And.intro hw.1 (Submodule.smul_mem _ a hw.2))

include fam in
theorem familyImage_mono {M N : PatchOpen X} (sub : M <= N) :
    familyImage X p v A z F fam M <= familyImage X p v A z F fam N := by
  intro b hb
  refine Exists.elim hb fun W hw => Exists.intro W (And.intro hw.1 ?_)
  exact allCuts_mono X p A z (sup_le_sup (le_refl W) sub) hw.2

set_option maxHeartbeats 1500000 in
include fam in
theorem common_charge (x : ComplexPoint X)
    (hit : forall N : PatchOpen X, Membership.mem N x ->
      Exists fun W => Membership.mem F W /\ Not (afterCut X p v A z (Max.max W N))) :
    Exists fun b => rationalPeriod X p v b = 1 /\
      forall N : PatchOpen X, Membership.mem N x ->
        Exists fun W => Membership.mem F W /\ Membership.mem (allCuts X p A z (Max.max W N)) b := by
  classical
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let I := familyImage X p v A z F fam
  let d (N) := Module.finrank Rat (I N)
  have possible : Exists fun r : Nat => Exists fun N : PatchOpen X =>
      Membership.mem N x /\ d N = r :=
    Exists.intro _ (Exists.intro Top.top (And.intro trivial rfl))
  refine Exists.elim (Nat.find_spec possible) fun N hn =>
    Exists.elim (hit N hn.1) fun W hw =>
    Exists.elim (unit_after_all_cuts X p v A z _ hw.2) fun b hb =>
    Exists.intro b (And.intro hb.2 ?_)
  have member : Membership.mem (I N) b := Exists.intro W (And.intro hw.1 hb.1)
  intro V hv
  have le : d N <= d (Min.min N V) := by
    rw [hn.2]
    exact Nat.find_min' possible (Exists.intro (Min.min N V)
      (And.intro (And.intro hn.1 hv) rfl))
  have eq : I (Min.min N V) = I N :=
    Submodule.eq_of_le_of_finrank_le (familyImage_mono X p v A z F fam inf_le_left) le
  exact familyImage_mono X p v A z F fam inf_le_right
    (show Membership.mem (I (Min.min N V)) b from eq.ge member)

/-- A single period-one class and center. After any neighborhood,
one quiet open works simultaneously against all proper cuts, even
when the cut is allowed to cross the quiet open. -/
def mobileUnit (x : ComplexPoint X) (b : PeriodDomain X p) : Prop :=
  rationalPeriod X p v b = 1 /\
  forall N : PatchOpen X, Membership.mem N x ->
    Exists fun U : PatchOpen X => away X A z <= U /\ U <= outside X A /\
      quietOn X p v U /\ Membership.mem (allCuts X p A z (Max.max U N)) b

set_option maxHeartbeats 1600000 in
theorem mobile_of_failure (off : vanishesOff X p v (Max.max A (pointClosed X z)))
    (no : Not (afterCut X p v A z Top.top)) :
    Exists fun x => Exists fun b => mobileUnit X p v A z x b := by
  refine Exists.elim (resistant_point X p v A z off no) fun G hg =>
    Exists.elim hg.2 fun x hx =>
    Exists.elim (common_charge X p v A z G hg.1 x hx) fun b hb =>
    Exists.intro x (Exists.intro b (And.intro hb.1 ?_))
  intro N hn
  refine Exists.elim (hb.2 N hn) fun W hw =>
    Exists.elim (hg.1.2.2 W hw.1 _ hg.1.1) fun T ht =>
    Exists.elim (hg.1.2.1 T ht.1) fun C hc => ?_
  let U := cutOpen X A T C
  have sub : away X A z <= U :=
    le_inf ht.2.2 (outside_le X (sup_le_sup le_rfl hc.1.1))
  refine Exists.intro U (And.intro sub (And.intro
    (inf_le_right.trans (outside_le X le_sup_left)) (And.intro hc.2 ?_)))
  refine Exists.elim (allCuts_attained X p A z (Max.max U N)) fun D hd => ?_
  have mem := allCuts_le X p A z _ (cut_join X z hc.1 hd.1) hw.2
  have i : cutOpen X A (Max.max W N) (Max.max C D) <= cutOpen X A (Max.max U N) D := by
    intro y hy
    have left := outside_le X (sup_le_sup (le_refl A) (le_sup_left : C <= Max.max C D)) hy.2
    have right := outside_le X (sup_le_sup (le_refl A) (le_sup_right : D <= Max.max C D)) hy.2
    exact And.intro (Or.elim hy.1 (fun h => Or.inl (And.intro (ht.2.1 h) left)) Or.inr) right
  apply hd.2.le
  refine Exists.elim mem fun d h => Exists.intro (openHomologyMap (2*p) i d) ?_
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) d).symm.trans h

end
end LegendreTensor.Hodge
