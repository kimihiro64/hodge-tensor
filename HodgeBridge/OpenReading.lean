/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CutObstruction

/-!
# Ambient period evaluations on analytic restrictions after a proper cut
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory siteDerived
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (A : Closeds X.left) (z : X.left)
    (S : PatchOpen X) (b : PeriodDomain X p)

abbrev EvenReading :=
  Quiver.Hom (openSource X S) (analyticTarget X (constantFieldSheafComplexInt Rat X) (2*p : Nat))

def rationalArrow (v : AmbientClass X (2*p)) : EvenReading X p S :=
  CategoryStruct.comp (openArrow X S)
    (derivedReading X _ (2*p : Nat)
      ((hypercohomologyAddEquivConstantCohomology Rat X (2*p)).symm v))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5100 in
omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem rationalArrow_ext (v : AmbientClass X (2*p)) :
    CategoryStruct.comp (rationalArrow X p S v) (rationalChange X (2*p)).hom =
      (onOpenExt X S (2*p) v).hom := by
  have eq := open_comparison X S (2*p)
    ((hypercohomologyAddEquivConstantCohomology Rat X (2*p)).symm v)
  rw [AddEquiv.apply_symm_apply] at eq
  exact eq.symm

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem rationalArrow_add (v w : AmbientClass X (2*p)) :
    rationalArrow X p S (v+w) = rationalArrow X p S v + rationalArrow X p S w := by
  apply (cancel_mono (rationalChange X (2*p)).hom).mp
  erw [Preadditive.add_comp, rationalArrow_ext, rationalArrow_ext, rationalArrow_ext]
  unfold onOpenExt
  erw [Ext.comp_add, Ext.add_hom]

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem rationalArrow_zero : rationalArrow X p S 0 = 0 := by
  have e := rationalArrow_add X p S 0 0
  rw [add_zero] at e
  exact (add_left_cancel (e.symm.trans (add_zero _).symm))

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem rationalArrow_sub (v w : AmbientClass X (2*p)) :
    rationalArrow X p S (v-w) = rationalArrow X p S v - rationalArrow X p S w := by
  apply eq_sub_iff_add_eq.mpr
  rw [<- rationalArrow_add, sub_add_cancel]

set_option maxHeartbeats 1300000 in
omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem rationalArrow_natural {T : PatchOpen X} (i : T <= S) (v : AmbientClass X (2*p)) :
    CategoryStruct.comp (openIn X i) (rationalArrow X p S v) = rationalArrow X p T v := by
  unfold rationalArrow
  rw [<- Category.assoc, openArrow_natural]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
theorem rationalArrow_quiet (v : AmbientClass X (2*p)) :
    rationalArrow X p S v = 0 <-> quietOn X p v S := by
  rw [quiet_open_iff]
  have eq := open_comparison_zero X S (2*p)
    ((hypercohomologyAddEquivConstantCohomology Rat X (2*p)).symm v)
  rw [AddEquiv.apply_symm_apply] at eq
  exact eq.symm

/-- Agreement is only required after one proper cut. The
global witness v and the cut can depend on the given arrow. -/
def representsAfter (f : EvenReading X p S) (v : AmbientClass X (2*p)) : Prop :=
  Exists fun D => stratumCut X z D /\
    CategoryStruct.comp (openIn X (inf_le_left : cutOpen X A S D <= S)) f =
      rationalArrow X p (cutOpen X A S D) v

variable {f g : EvenReading X p S} {v w : AmbientClass X (2*p)}

theorem representsAfter.ambient (u : AmbientClass X (2*p)) :
    representsAfter X p A z S (rationalArrow X p S u) u :=
  Exists.intro Bot.bot (And.intro (And.intro bot_le (fun h => h))
    (rationalArrow_natural X p S inf_le_left u))

theorem representsAfter.zero : representsAfter X p A z S 0 0 := by
  rw [<- rationalArrow_zero X p S]
  exact representsAfter.ambient X p A z S 0

set_option maxHeartbeats 1350000 in
private theorem extend_agreement {D E : Closeds X.left} (le : D <= E)
    (eq : CategoryStruct.comp (openIn X (inf_le_left : cutOpen X A S D <= S)) f =
      rationalArrow X p (cutOpen X A S D) v) :
    CategoryStruct.comp (openIn X (inf_le_left : cutOpen X A S E <= S)) f =
      rationalArrow X p (cutOpen X A S E) v := by
  let j : cutOpen X A S E <= cutOpen X A S D :=
    inf_le_inf le_rfl (outside_le X (sup_le_sup le_rfl le))
  let i : cutOpen X A S D <= S := inf_le_left
  exact (congrArg (fun m => CategoryStruct.comp m f) (openIn_trans X j i).symm).trans
    ((Category.assoc (openIn X j) (openIn X i) f).trans
      ((congrArg (fun m => CategoryStruct.comp (openIn X j) m) eq).trans
        (rationalArrow_natural X p _ j v)))

theorem representsAfter.sub (hf : representsAfter X p A z S f v)
    (hg : representsAfter X p A z S g w) : representsAfter X p A z S (f-g) (v-w) := by
  refine Exists.elim hf fun D hd => Exists.elim hg fun E he =>
    Exists.intro _ (And.intro (cut_join X z hd.1 he.1) ?_)
  rw [Preadditive.comp_sub, rationalArrow_sub,
    extend_agreement X p A S (le_sup_left : D <= Max.max D E) hd.2,
    extend_agreement X p A S (le_sup_right : E <= Max.max D E) he.2]
  rfl

theorem representsAfter.add (hf : representsAfter X p A z S f v)
    (hg : representsAfter X p A z S g w) : representsAfter X p A z S (f+g) (v+w) := by
  have eq := representsAfter.sub X p A z S hf
    (representsAfter.sub X p A z S (representsAfter.zero X p A z S) hg)
  rw [zero_sub, zero_sub, sub_neg_eq_add, sub_neg_eq_add] at eq
  exact eq

set_option maxHeartbeats 1500000 in
/-- Only the ambient image of a cycle must be fixed. The evaluating
class is independent of all choices modulo that observer. -/
theorem representsAfter.unique (mem : Membership.mem (allCuts X p A z S) b)
    (hf : representsAfter X p A z S f v)
    (hg : representsAfter X p A z S f w) :
    rationalPeriod X p v b = rationalPeriod X p w b := by
  have h := representsAfter.sub X p A z S hf hg
  rw [sub_self] at h
  refine Exists.elim h fun D hd => Exists.elim (allCuts_le X p A z S hd.1 mem) fun d he => ?_
  have eq := hd.2
  rw [comp_zero] at eq
  have zero := (rationalArrow_quiet X p _ _).mp eq.symm d
  have hzero : rationalPeriod X p (v-w) b = 0 :=
    (congrArg (rationalPeriod X p (v-w)) he.symm).trans zero
  apply sub_eq_zero.mp
  rw [map_sub, LinearMap.sub_apply] at hzero
  exact hzero

end
end LegendreTensor.Hodge
