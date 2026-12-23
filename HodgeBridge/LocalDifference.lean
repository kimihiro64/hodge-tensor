/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PatchLift

/-!
# A local measurement and the boundary detecting its failure to extend
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

local macro "higherBoundaryMap" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "\u03b4")
local macro "higherExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2081")

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

variable (A : Closeds X.left) (z : X.left) (a : linkClass X p (Min.min V U))

variable (B C : Opens (TopCat.of (ComplexPoint X)))

/-- A local class on the union relative to its second piece. -/
abbrev windowPair :=
  nestedPair (show C <= Max.max B C from le_sup_right)

abbrev windowClass := RelativeCohomology Rat (windowPair X B C) (2*p)

def windowValue (c : windowClass X p B C) :
    Module.Dual Rat (OpenGroup (2*p) (Max.max B C)) :=
  (relativeCohomologyEquivDualHomology Rat (windowPair X B C) (2*p) c).comp
    (relativeHomologyProjection Rat (windowPair X B C) (2*p)).hom

def readsLeft (c : windowClass X p B C) : Prop :=
  forall b : OpenGroup (2*p) B,
    windowValue X p B C c (openHomologyMap (2*p) (show B <= Max.max B C from le_sup_left) b) =
      rationalPeriod X p v (openHomologyMap (2*p) (show B <= Top.top from le_top) b)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem window_right (c : windowClass X p B C) (d : OpenGroup (2*p) C) :
    windowValue X p B C c (openHomologyMap (2*p) (show C <= Max.max B C from le_sup_right) d) =
      0 := by
  let P := windowPair X B C
  have zero := (relativeProjection_eq_zero_iff P (2*p)
    (openHomologyMap (2*p) (show C <= Max.max B C from le_sup_right) d)).mpr
      (Exists.intro d rfl)
  exact (congrArg (relativeCohomologyEquivDualHomology Rat P (2*p) c) zero).trans (map_zero _)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Agreement on the union is tested before pushing into X. Quietness
on the intersection suffices to recover the left period exactly. -/
theorem window_class (quiet : quietOn X p v (Min.min B C)) :
    Exists fun c => readsLeft X p v B C c := by
  let P := windowPair X B C
  let i : B <= Max.max B C := le_sup_left
  let l : Min.min B C <= B := inf_le_left
  let f := (rationalPeriod X p v).comp
    (openHomologyMap (2*p) (show B <= Top.top from le_top))
  let g := (relativeHomologyProjection Rat P (2*p)).hom.comp (openHomologyMap (2*p) i)
  have mem : Membership.mem (LinearMap.range g.dualMap) f := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro b hb
    refine Exists.elim ((relativeProjection_eq_zero_iff P (2*p)
      (openHomologyMap (2*p) i b)).mp hb) fun d hd =>
      Exists.elim (shared_open_class (2*p) B C b d hd.symm) fun a ha => ?_
    rw [<- ha]
    exact (congrArg (rationalPeriod X p v)
      (DFunLike.congr_fun (openHomologyMap_comp (2*p) l le_top) a).symm).trans (quiet a)
  refine Exists.elim mem fun h hh => ?_
  let e := relativeCohomologyEquivDualHomology Rat P (2*p)
  refine Exists.intro (e.symm h) ?_
  intro b
  change e (e.symm h) (g b) = f b
  rw [e.apply_symm_apply]
  exact DFunLike.congr_fun hh b

abbrev ambientWindow (N : Opens (TopCat.of (ComplexPoint X))) :=
  nestedPair (show N <= Top.top from le_top)

/-- Connecting homomorphism from the ambient pair to the union. -/
def windowBoundary (N : Opens (TopCat.of (ComplexPoint X))) :
    LinearMap (RingHom.id Rat) (RelativeHomology Rat (ambientWindow X N) (2*p+1))
      (OpenGroup (2*p) N) :=
  (higherBoundaryMap (relativeChainShortComplex_shortExact Rat (ambientWindow X N))
    (2*p+1) (2*p) rfl).hom

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem window_boundary_iff (N : Opens (TopCat.of (ComplexPoint X))) (d : OpenGroup (2*p) N) :
    openHomologyMap (2*p) (show N <= Top.top from le_top) d = 0 <->
      Exists fun a => windowBoundary X p N a = d := by
  have ex := higherExact (relativeChainShortComplex_shortExact Rat (ambientWindow X N))
    (2*p+1) (2*p) rfl
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex d

/-- The ambient cancellation becomes a genuine relative class one
degree higher. Every local left reading sees the same nonzero value. -/
theorem window_difference (quiet : quietOn X p v (Min.min B C))
    (b : OpenGroup (2*p) B) (d : OpenGroup (2*p) C)
    (same : openHomologyMap (2*p) (show B <= Top.top from le_top) b =
      openHomologyMap (2*p) (show C <= Top.top from le_top) d)
    (one : rationalPeriod X p v
      (openHomologyMap (2*p) (show B <= Top.top from le_top) b) = 1) :
    let r := openHomologyMap (2*p) (show B <= Max.max B C from le_sup_left) b -
      openHomologyMap (2*p) (show C <= Max.max B C from le_sup_right) d
    (Exists fun c => readsLeft X p v B C c) /\
      Exists fun a => windowBoundary X p (Max.max B C) a = r /\
        Not (a = 0) /\
        forall c, readsLeft X p v B C c ->
          windowValue X p B C c (windowBoundary X p (Max.max B C) a) = 1 := by
  intro r
  let i : B <= Max.max B C := le_sup_left
  let j : C <= Max.max B C := le_sup_right
  have zero : openHomologyMap (2*p) (show Max.max B C <= Top.top from le_top) r = 0 := by
    unfold r
    rw [map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) b).symm.trans
      (same.trans (DFunLike.congr_fun (openHomologyMap_comp (2*p) j le_top) d))
  have first := window_class X p v B C quiet
  refine And.intro first (Exists.elim ((window_boundary_iff X p _ r).mp zero) fun a ha => ?_)
  have value (c) (good : readsLeft X p v B C c) :
      windowValue X p B C c (windowBoundary X p (Max.max B C) a) = 1 := by
    rw [ha]
    unfold r
    rw [map_sub, good, window_right, sub_zero, one]
  refine Exists.intro a (And.intro ha (And.intro ?_ value))
  intro h
  refine Exists.elim first fun c hc => ?_
  have e := value c hc
  rw [h, map_zero, map_zero] at e
  exact zero_ne_one e

end
end LegendreTensor.Hodge
