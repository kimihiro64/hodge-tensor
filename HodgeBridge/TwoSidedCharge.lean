/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FixedCharge

/-!
# Survival under deletion from both opens
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (A : Closeds X.left) (z : X.left)

variable (U V : PatchOpen X) (x : ComplexPoint X) (b : PeriodDomain X p)

set_option maxHeartbeats 1500000 in
private theorem extend_quiet (lo : away X A z <= U) (hi : U <= outside X A)
    (quiet : quietOn X p v U) :
    Exists fun T => U <= T /\ maximalQuiet X p v A z T := by
  let Q := Subtype (fun T : PatchOpen X =>
    U <= T /\ T <= outside X A /\ quietOn X p v T)
  have first : Nonempty Q := Nonempty.intro (Subtype.mk U
    (And.intro le_rfl (And.intro hi quiet)))
  have bound (c : Set Q) (chain : IsChain (fun x y => x <= y) c) (ne : c.Nonempty) :
      BddAbove c := by
    have ni : Nonempty c := ne.to_subtype
    let B (i : c) := i.val.val
    let R := iSup B
    have cover (y) (hy : Membership.mem R y) :
        Membership.mem U y \/ Exists fun i => Membership.mem (B i) y :=
      Or.inr (Opens.mem_iSup.mp hy)
    have dir : Directed (fun x y => x <= y) B := by
      intro i j
      refine Exists.elim (chain.directedOn _ i.property _ j.property) fun a ha =>
        Exists.intro (Subtype.mk a ha.1) (And.intro ha.2.1 ha.2.2)
    have low : U <= R :=
      ni.elim fun i => i.val.property.1.trans (le_iSup B i)
    have high : R <= outside X A := iSup_le fun i => i.val.property.2.1
    have zero : quietOn X p v R := by
      intro d
      refine Exists.elim (finite_open_carrier (Y := TopCat.of (ComplexPoint X))
        low (le_iSup B) cover (2*p) d) fun s hs => Exists.elim hs fun a ha =>
        Exists.elim (dir.finset_le s) fun i hi => ?_
      have le : addPatches U B s <= B i :=
        sup_le i.val.property.1 (Finset.sup_le hi)
      have part := quietOn.shrink X p v i.val.property.2.2 le
      rw [<- ha]
      exact (congrArg (rationalPeriod X p v) (DFunLike.congr_fun
        (openHomologyMap_comp (2*p) (patches_le low (le_iSup B) s) le_top) a).symm).trans
          (part a)
    refine Exists.intro (Subtype.mk R (And.intro low (And.intro high zero))) ?_
    intro a ha
    exact le_iSup B (Subtype.mk a ha)
  refine Exists.elim (zorn_le_nonempty bound) fun a ha =>
    Exists.intro a.val (And.intro a.property.1 (And.intro (lo.trans a.property.1)
      (And.intro a.property.2.1 (And.intro a.property.2.2 ?_))))
  intro W h i q
  let b : Q := Subtype.mk W (And.intro (a.property.1.trans h) (And.intro i q))
  exact ha (show a <= b from h)

theorem cut_carries {D : Closeds X.left} (hd : stratumCut X z D)
    (mem : Membership.mem (allCuts X p A z (Max.max U V)) b) :
    carriesUnit X p (cutOpen X A U D) b (cutOpen X A V D) := by
  have i : cutOpen X A (Max.max U V) D <= Max.max (cutOpen X A V D) (cutOpen X A U D) := by
    intro y hy
    exact Or.elim hy.1 (fun h => Or.inr (And.intro h hy.2)) (fun h => Or.inl (And.intro h hy.2))
  refine Exists.elim (allCuts_le X p A z _ hd mem) fun d h =>
    Exists.intro (openHomologyMap (2*p) i d) ?_
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) d).symm.trans h

theorem mobileUnit.mem_outsideImage (m : mobileUnit X p v A z x b) :
    Membership.mem (outsideImage X p A) b := by
  refine Exists.elim (m.2 Top.top trivial) fun W hw => ?_
  have hd : stratumCut X z Bot.bot := And.intro bot_le (fun h => h)
  have i : cutOpen X A (Max.max W Top.top) Bot.bot <= outside X A :=
    inf_le_right.trans (outside_le X le_sup_left)
  refine Exists.elim (allCuts_le X p A z _ hd hw.2.2.2) fun d h =>
    Exists.intro (openHomologyMap (2*p) i d) ?_
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) d).symm.trans h

/-- For every chart one maximal quiet open suffices for all cuts.
The cut can remove points on either side of the transition. -/
theorem mobileUnit.maximal (m : mobileUnit X p v A z x b) (hx : Membership.mem V x) :
    Exists fun T => maximalQuiet X p v A z T /\
      forall D, stratumCut X z D ->
        carriesUnit X p (cutOpen X A T D) b (cutOpen X A V D) := by
  refine Exists.elim (m.2 V hx) fun W hw =>
    Exists.elim (extend_quiet X p v A z W hw.1 hw.2.1 hw.2.2.1) fun T ht =>
    Exists.intro T (And.intro ht.2 ?_)
  intro D hd
  exact cut_carries X p A z T V b hd
    (allCuts_mono X p A z (sup_le_sup ht.1 (le_refl V)) hw.2.2.2)

set_option maxHeartbeats 1600000 in
/-- Excluding mobile observers at all centers yields a proper support
and removes the original unit at the required depth. -/
theorem support_of_no_mobile (off : vanishesOff X p v (Max.max A (pointClosed X z)))
    (k : Nat) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)
    (no : forall y c, Not (mobileUnit X p v A z y c)) :
    Exists fun D => stratumCut X z D /\ codimAtLeast X (k+1) D /\
      vanishesOff X p v (Max.max A D) /\
      Module.finrank Rat (outsideImage X p (Max.max A D)) <
        Module.finrank Rat (outsideImage X p A) /\
      (k+1 = p ->
        let w := patchPush X p A u
        Exists fun y : X.left => Membership.mem (D : Set X.left) y /\
          Exists fun h : Order.coheight y = p => Not (componentPeriod X p y h w = 0) /\
            scalarRepair X p w /\ patchSaving X p w) := by
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  have ok : afterCut X p v A z Top.top := by
    by_contra miss
    exact Exists.elim (mobile_of_failure X p v A z off miss) fun y hy =>
      Exists.elim hy fun c hc => no y c hc
  refine Exists.elim ok fun D hd => ?_
  have depth := proper_depth X z D hd.1.1 hd.1.2 k hz
  have zero : vanishesOff X p v (Max.max A D) := by
    intro t ht
    refine Exists.elim ht fun d e => ?_
    rw [<- e]
    exact quietOn.shrink X p v hd.2 (le_inf le_top le_rfl) d
  let x := patchPush X p A u
  have no : Not (Membership.mem (outsideImage X p (Max.max A D)) x) :=
    fun h => one_ne_zero (unit.symm.trans (zero _ h))
  have strict : outsideImage X p (Max.max A D) < outsideImage X p A :=
    lt_of_le_not_ge (outsideImage_anti X p le_sup_left)
      (fun back => no (back (show Membership.mem (outsideImage X p A) x from Exists.intro u rfl)))
  refine Exists.intro D (And.intro hd.1 (And.intro depth (And.intro zero (And.intro
    (Submodule.finrank_lt_finrank_of_lt strict) ?_))))
  intro last
  have deep := weaken_depth X last.ge depth
  have block : Not (representedIn (2*p) (outside X D) Top.top x) := by
    intro lift
    refine Exists.elim ((refine_iff_image X p A D deep u).mpr lift.choose_spec)
      fun i hi => Exists.elim hi fun d h => no (Exists.intro d ?_)
    exact (patchPush_refine X p le_sup_left d).symm.trans (congrArg (patchPush X p A) h)
  refine Exists.elim (detect_inside X p D deep x block) fun y hy =>
    Exists.elim hy.2 fun h hit => ?_
  have pay := (price_component X p x y h hit).2
  exact Exists.intro y (And.intro hy.1 (Exists.intro h (And.intro hit
    (And.intro pay (scalarRepair.saving X p x pay)))))

end
end LegendreTensor.Hodge
