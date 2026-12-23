/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PatchSingular

/-!
# Patch periods commute with restriction, including the ambient normalization
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase)

local macro "patchZero" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080")
local macro "patchAssoc" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080_comp_mk\u2080_assoc")

abbrev patchPull {S T : PatchOpen X} (i : T <= S) (n : Nat)
    (f : Ext.{0} (openFree X S) (constantRat X) n) :=
  (patchZero ((siteFree X).map (homOfLE i))).comp f (zero_add n)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4300 in
theorem voidForget_natural {S T : PatchOpen X} (i : T <= S) (n : Nat)
    (a : voidClass X S n) :
    voidForget X T n (CategoryTheory.Sheaf.relH.restrict (constantRat X)
      (voidIn X S) (voidIn X T) (homOfLE le_rfl) (homOfLE i) (Subsingleton.elim _ _) n a) =
      patchPull X i n (voidForget X S n a) := by
  change (patchZero _).comp ((patchZero _).comp a (zero_add n)) (zero_add n) =
    (patchZero _).comp ((patchZero _).comp a (zero_add n)) (zero_add n)
  rw [patchAssoc, patchAssoc]
  simp [CategoryTheory.Sheaf.pairSheafMap]

theorem voidPair_empty (S : PatchOpen X) : IsEmpty (voidPair X S).snd := by
  constructor
  intro y
  exact y.property.2 (Set.mem_univ _)

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
def patchPeriods (S : PatchOpen X) (n : Nat) :
    AddEquiv (Ext.{0} (openFree X S) (constantRat X) n)
      (Module.Dual Rat (OpenGroup n S)) := by
  let P := voidPair X S
  haveI : IsIso (relativeChainProjection Rat P) := emptyPairProjection_isIso P (voidPair_empty X S)
  let e := HomologicalComplex.homologyMapIso (asIso (relativeChainProjection Rat P)) n
  exact (((voidForget X S n).symm.trans (voidSingular X S n)).trans
    (relativeCohomologyEquivDualHomology Rat P n).toAddEquiv).trans
      e.toLinearEquiv.dualMap.toAddEquiv

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5000 in
theorem patchPeriods_apply (S : PatchOpen X) (n : Nat)
    (f : Ext.{0} (openFree X S) (constantRat X) n) (c : OpenGroup n S) :
    patchPeriods X S n f c =
      relativeCohomologyEquivDualHomology Rat (voidPair X S) n
        (voidSingular X S n ((voidForget X S n).symm f))
        ((relativeHomologyProjection Rat (voidPair X S) n).hom c) := by
  dsimp only [patchPeriods, AddEquiv.trans_apply]
  rfl

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5200 in
theorem patchPeriods_natural {S T : PatchOpen X} (i : T <= S) (n : Nat)
    (f : Ext.{0} (openFree X S) (constantRat X) n) (d : OpenGroup n T) :
    patchPeriods X T n (patchPull X i n f) d = patchPeriods X S n f (openHomologyMap n i d) := by
  let a := (voidForget X S n).symm f
  have h := voidForget_natural X i n a
  unfold a at h
  rw [AddEquiv.apply_symm_apply] at h
  rw [patchPeriods_apply, patchPeriods_apply, <- h, AddEquiv.symm_apply_apply, voidSingular_natural,
    relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  exact congrArg (relativeCohomologyEquivDualHomology Rat (voidPair X S) n
    (voidSingular X S n a)) (relativeProjection_natural (voidMap X i) n d)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5400 in
theorem patchPeriods_ambient (S : PatchOpen X) (n : Nat)
    (v : AmbientClass X n) (d : OpenGroup n S) :
    patchPeriods X S n (onOpenExt X S n v) d =
      periodEquiv X n v (openHomologyMap n le_top d) := by
  let e := CategoryTheory.Sheaf.H'.addEquivTerminal isTerminalTop (constantRat X) n
  have eq : onOpenExt X S n v = patchPull X (le_top : S <= Top.top) n (e.symm v) := by
    let j := (siteFree X).map (homOfLE (le_top : S <= Top.top))
    change (patchZero (CategoryStruct.comp j (generatorIso X).hom)).comp v _ =
      (patchZero j).comp ((patchZero (generatorIso X).hom).comp v (zero_add n)) _
    rw [patchAssoc]
  rw [eq]
  refine (patchPeriods_natural X (le_top : S <= Top.top) n (e.symm v) d).trans ?_
  let y := openHomologyMap n (le_top : S <= Top.top) d
  exact (patchPeriods_apply X Top.top n (e.symm v) y).trans (periodEquiv_apply X n v y).symm

end
end LegendreTensor.Hodge
