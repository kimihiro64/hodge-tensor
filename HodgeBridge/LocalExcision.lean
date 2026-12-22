/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import JointLocalization

/-!
# Excision of an ambient observer through the actual overlap
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

/-- A matched boundary together with a lift to the specified
ambient observer. The class on the union need not be unique. -/
def linkLift (b : PeriodDomain X p) (w : OpenGroup (2*p-1) (Min.min V U)) : Prop :=
  Exists fun d : OpenGroup (2*p) (Max.max V U) =>
    matched p hp U V w d /\
      openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top) d = b

set_option maxHeartbeats 1100000 in
theorem transition_exists [ContractibleSpace V] (quiet : quietOn X p v U) :
    Exists fun T => overlapReading p hp U V (onUnion X p U V v) T := by
  apply read_overlap
  intro d
  exact (congrArg (rationalPeriod X p v)
    (DFunLike.congr_fun (openHomologyMap_comp (2*p)
      (show U <= Max.max V U from le_sup_right) le_top) d).symm).trans (quiet d)

theorem read_link (T : Module.Dual Rat (OpenGroup (2*p-1) (Min.min V U)))
    (read : overlapReading p hp U V (onUnion X p U V v) T)
    (b : PeriodDomain X p) (w : OpenGroup (2*p-1) (Min.min V U))
    (lift : linkLift X p hp U V b w) :
    T w = rationalPeriod X p v b := by
  refine Exists.elim lift fun d hd => ?_
  exact (read w d hd.1).trans (congrArg (rationalPeriod X p v) hd.2)

local macro "linkExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2081")

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4500 in
omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- Retain a cycle on the smaller overlap. It dies in each patch
separately and its push to the larger overlap still reads b. -/
theorem excise_link (D : Opens (TopCat.of (ComplexPoint X))) (le : D <= V)
    (d : OpenGroup (2*p) (Max.max D U)) (b : PeriodDomain X p)
    (hit : openHomologyMap (2*p) (show Max.max D U <= Top.top from le_top) d = b) :
    Exists fun y : OpenGroup (2*p-1) (Min.min D U) =>
      openHomologyMap (2*p-1) (show Min.min D U <= D from inf_le_left) y = 0 /\
      openHomologyMap (2*p-1) (show Min.min D U <= U from inf_le_right) y = 0 /\
      linkLift X p hp U V b (openHomologyMap (2*p-1) (inf_le_inf le le_rfl) y) := by
  let Y := TopCat.of (ComplexPoint X)
  let i : U <= Max.max V U := le_sup_right
  let j : V <= Max.max V U := le_sup_left
  let k : Min.min D U <= Min.min V U := inf_le_inf le le_rfl
  let l : Max.max D U <= Max.max V U := sup_le_sup le le_rfl
  let m : Quiver.Hom (cutPair D U) (cutPair V U) :=
    openInclusionPairMap Y (homOfLE inf_le_left) (homOfLE inf_le_left)
      (homOfLE le) (homOfLE k)
  refine Exists.elim (project_cut i (le.trans j) le_rfl (2*p) d) fun a ha => ?_
  let y := lowerBoundary (cutPair D U) p hp a
  have matchV : matched p hp U V (openHomologyMap (2*p-1) k y)
      (openHomologyMap (2*p) l d) := by
    refine Exists.intro (relativeHomologyMap Rat (2*p) m a)
      (And.intro (boundary_map m p hp a).symm ?_)
    have eq : CategoryStruct.comp m (cutMap i j) = cutMap i (le.trans j) := rfl
    rw [<- eq, relativeHomologyMap_comp, LinearMap.comp_apply] at ha
    exact ha
  refine Exists.intro y (And.intro ?_ (And.intro ?_
    (Exists.intro (openHomologyMap (2*p) l d) (And.intro matchV ?_))))
  next =>
    let P := cutPair D U
    have ex := linkExact (relativeChainShortComplex_shortExact Rat P) (2*p) (2*p-1)
      (by change 2*p-1+1 = 2*p; omega)
    have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex
    exact (he _).mpr (Exists.intro a rfl)
  next =>
    have killed := matched_killed p hp U V matchV
    exact (DFunLike.congr_fun (openHomologyMap_comp (2*p-1) k inf_le_right) y).trans killed
  next =>
    exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) l le_top) d).symm.trans hit

end
end LegendreTensor.Hodge
