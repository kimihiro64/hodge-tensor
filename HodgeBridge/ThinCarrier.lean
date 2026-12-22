/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import QuietCarrier

/-!
# Empty relative interior of a minimal analytic carrier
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

/-- The analytic exception, restricted to the original open. -/
def exceptionSet : Set (ComplexPoint X) :=
  {y | Membership.mem (outside X A) y /\ Not (Membership.mem U y)}

include maximal in
theorem exception_inside (y : ComplexPoint X) (mem : Membership.mem (exceptionSet X A U) y) :
    Membership.mem (cycleComponentSupport X z) y := by
  by_contra no
  exact mem.2 (maximal.1 (And.intro trivial (fun m => Or.elim m mem.1.2 no)))

set_option maxHeartbeats 1300000 in
include maximal in
/-- Every neighborhood of an exceptional point, when adjoined to U,
restores a class with nonzero period. -/
theorem exception_charge (y : ComplexPoint X) (mem : Membership.mem (exceptionSet X A U) y)
    (W : Opens (TopCat.of (ComplexPoint X))) (hy : Membership.mem W y)
    (le : W <= outside X A) :
    Exists fun d : OpenGroup (2*p) (Max.max W U) =>
      Not (onUnion X p U W v d = 0) := by
  by_contra! all
  exact mem.2 (maximal.2.2.2 _ le_sup_right (sup_le le maximal.2.1) all (Or.inl hy))

set_option maxHeartbeats 1500000 in
include maximal in
private theorem cut_charged (y : ComplexPoint X)
    (mem : Membership.mem (exceptionSet X A U) y)
    (W : Opens (TopCat.of (ComplexPoint X))) (hy : Membership.mem W y)
    (le : W <= outside X A) :
    Not (Subsingleton (RelativeCohomology Rat (cutPair W U) (2*p))) := by
  intro sub
  have die (a : RelativeHomology Rat (cutPair W U) (2*p)) : a = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff Rat _).mp
    intro f
    refine Exists.elim ((relativeCohomologyEquivDualHomology Rat (cutPair W U)
      (2*p)).surjective f) fun c hc => ?_
    rw [<- hc, sub.elim c 0, map_zero]
    rfl
  refine Exists.elim (exception_charge X p v A z U maximal y mem W hy le) fun d hd => ?_
  let i : U <= Max.max W U := le_sup_right
  let j : W <= Max.max W U := le_sup_left
  refine Exists.elim (project_cut i j le_rfl (2*p) d) fun a ha => ?_
  have eq : openHomologyMap (2*p) (le_rfl.trans (sup_le j i)) d = d :=
    (DFunLike.congr_fun (show openHomologyMap (2*p) (le_refl (Max.max W U)) = LinearMap.id by
      unfold openHomologyMap homologyMap
      rw [show homOfLE (le_refl (Max.max W U)) = CategoryStruct.id _ from rfl,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id]) d)
  rw [eq, die a, map_zero] at ha
  refine Exists.elim ((relativeProjection_eq_zero_iff (nestedPair i) (2*p) d).mp
    ha.symm) fun b hb => ?_
  have same : openHomologyMap (2*p) i b = d := hb
  apply hd
  rw [<- same]
  exact (congrArg (rationalPeriod X p v)
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) b).symm).trans
      (maximal.2.2.1 b)

/-- Relative to the smooth part of the current stratum, the
exception is closed and every neighborhood meets the quiet part. -/
def thinCarrier : Prop :=
  maximalQuiet X p v A z U /\
    forall y : ComplexPoint X, Membership.mem (exceptionSet X A U) y ->
      forall N : Opens (TopCat.of (ComplexPoint X)), Membership.mem N y ->
        Exists fun b : ComplexPoint X => Membership.mem N b /\
          Membership.mem U b /\ Membership.mem (cycleComponentSupport X z) b

set_option maxHeartbeats 1300000 in
theorem thin_carrier (k : Nat) (lt : k < p) (clean : cleanComponent X p k v A z) :
    Exists fun V => thinCarrier X p v A z V := by
  refine Exists.elim (maximal_quiet X p v A z clean.2.2.2.2) fun V hv =>
    Exists.intro V (And.intro hv ?_)
  intro y mem N hn
  have hz := exception_inside X p v A z V hv y mem
  refine Exists.elim (small_cut_zero X p k v lt clean y mem.1 hz N hn) fun W hw => ?_
  by_contra bad
  have meet : Min.min W V = Min.min W (away X A z) := by
    refine le_antisymm ?_ (inf_le_inf le_rfl hv.1)
    intro b hb
    refine And.intro hb.1 (And.intro trivial ?_)
    intro h
    exact Or.elim h (hw.2.1 hb.1).2 (fun e =>
      bad (Exists.intro b (And.intro (hw.1 hb.1) (And.intro hb.2 e))))
  have eq : cutPair W V = cutPair W (away X A z) := by
    unfold cutPair
    congr 1
  apply cut_charged X p v A z V hv y mem W hw.2.2.1 hw.2.1
  rw [eq]
  exact hw.2.2.2

end
end LegendreTensor.Hodge
