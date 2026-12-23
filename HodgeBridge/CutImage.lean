/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import QuietFamily

/-!
# One homology image after all proper cuts on both sides
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (A : Closeds X.left) (z : X.left)

variable (W : PatchOpen X)

/-- The cut is applied to the entire open W. -/
def cutOpen (D : Closeds X.left) : PatchOpen X :=
  Min.min W (outside X (Max.max A D))

def cutImage (D : Closeds X.left) : Submodule Rat (PeriodDomain X p) :=
  LinearMap.range (openHomologyMap (2*p) (show cutOpen X A W D <= Top.top from le_top))

def allCuts : Submodule Rat (PeriodDomain X p) :=
  iInf (fun D : Subtype (stratumCut X z) => cutImage X p A W D.val)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem cut_join {D E : Closeds X.left} (d : stratumCut X z D) (e : stratumCut X z E) :
    stratumCut X z (Max.max D E) :=
  And.intro (sup_le d.1 e.1) (fun m => Or.elim m d.2 e.2)

theorem cutImage_mono {V W : PatchOpen X} {D E : Closeds X.left}
    (openLe : V <= W) (cutLe : E <= D) : cutImage X p A V D <= cutImage X p A W E := by
  have i : cutOpen X A V D <= cutOpen X A W E :=
    inf_le_inf openLe (outside_le X (sup_le_sup le_rfl cutLe))
  intro b hb
  refine Exists.elim hb fun d hd => Exists.intro (openHomologyMap (2*p) i d) ?_
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) d).symm.trans hd

theorem allCuts_le {D : Closeds X.left} (h : stratumCut X z D) :
    allCuts X p A z W <= cutImage X p A W D :=
  iInf_le _ (Subtype.mk D h)

theorem allCuts_mono {V W : PatchOpen X} (i : V <= W) :
    allCuts X p A z V <= allCuts X p A z W := by
  unfold allCuts
  exact iInf_mono (fun _ => cutImage_mono X p A i le_rfl)

set_option maxHeartbeats 1300000 in
/-- One deletion computes the intersection, including on an
analytic open whose own homology need not be finite dimensional. -/
theorem allCuts_attained :
    Exists fun D => stratumCut X z D /\ cutImage X p A W D = allCuts X p A z W := by
  classical
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let r (D) := Module.finrank Rat (cutImage X p A W D)
  have choices : Exists fun n : Nat => Exists fun D => stratumCut X z D /\ r D = n :=
    Exists.intro _ (Exists.intro Bot.bot
      (And.intro (And.intro bot_le (fun h => h)) rfl))
  refine Exists.elim (Nat.find_spec choices) fun D hd =>
    Exists.intro D (And.intro hd.1 (le_antisymm ?_ (allCuts_le X p A z W hd.1)))
  unfold allCuts
  refine le_iInf (fun E => ?_)
  let C := Max.max D E.val
  have low : r D <= r C := by
    rw [hd.2]
    exact Nat.find_min' choices (Exists.intro C (And.intro (cut_join X z hd.1 E.property) rfl))
  have eq : cutImage X p A W C = cutImage X p A W D :=
    Submodule.eq_of_le_of_finrank_le (cutImage_mono X p A le_rfl le_sup_left) low
  exact eq.ge.trans (cutImage_mono X p A le_rfl le_sup_right)

set_option maxHeartbeats 1300000 in
theorem unit_after_all_cuts (bad : Not (afterCut X p v A z W)) :
    Exists fun b => Membership.mem (allCuts X p A z W) b /\ rationalPeriod X p v b = 1 := by
  refine Exists.elim (allCuts_attained X p A z W) fun D hd => ?_
  have charge : Exists fun d : OpenGroup (2*p) (cutOpen X A W D) =>
      Not (rationalPeriod X p v
        (openHomologyMap (2*p) (show cutOpen X A W D <= Top.top from le_top) d) = 0) := by
    by_contra! quiet
    exact bad (Exists.intro D (And.intro hd.1 quiet))
  refine Exists.elim charge fun d h => ?_
  let b := openHomologyMap (2*p) (show cutOpen X A W D <= Top.top from le_top) d
  let a := rationalPeriod X p v b
  have ne : Not (a = 0) := h
  have mem : Membership.mem (allCuts X p A z W) b := hd.2.le (Exists.intro d rfl)
  refine Exists.intro (HSMul.hSMul (Inv.inv a) b)
    (And.intro (Submodule.smul_mem _ _ mem) ?_)
  exact (map_smul (rationalPeriod X p v) (Inv.inv a) b).trans
    ((smul_eq_mul (Inv.inv a) a).trans ((mul_comm _ _).trans
      ((div_eq_mul_inv a a).symm.trans (div_self ne))))

end
end LegendreTensor.Hodge
