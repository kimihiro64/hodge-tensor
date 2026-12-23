/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ReadingObstruction

/-!
# Singular comparison for the source of a reading on an arbitrary open
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

open TopCat.Sheaf
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase)

abbrev voidOpen : PatchOpen X := (Top.top : Closeds (ComplexPoint X)).compl

theorem voidOpen_bot : voidOpen X = Bot.bot := by
  ext
  simp [voidOpen]

theorem void_le (S : PatchOpen X) : voidOpen X <= S :=
  (voidOpen_bot X).le.trans bot_le

abbrev voidIn (S : PatchOpen X) := homOfLE (void_le X S)

abbrev voidPair (S : PatchOpen X) : TopPair.{0} :=
  openInclusionPair (TopCat.of (ComplexPoint X)) (Opens.infLELeft S (voidOpen X))

abbrev voidClass (S : PatchOpen X) (n : Nat) :=
  CategoryTheory.Sheaf.relH (constantRat X) n (voidIn X S)

-- The free sheaf on the excluded open is zero.
local macro "voidProjection" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.cokernel "\u03c0")
local macro "voidProjectionIso" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.cokernel "\u03c0_of_zero")

set_option maxHeartbeats 1400000 in
def voidForget (S : PatchOpen X) (n : Nat) : AddEquiv (voidClass X S n)
    (Ext.{0} (openFree X S) (constantRat X) n) := by
  let f := (siteFree X).map (voidIn X S)
  have hz : f = 0 :=
    (isZero_freeAbelianSheaf_of_eq_bot _ _ (voidOpen_bot X)).eq_of_src _ _
  haveI : IsIso (voidProjection f) := voidProjectionIso hz
  exact Ext.precompAddEquiv (asIso (voidProjection f)) (constantRat X) n

def voidMap {S T : PatchOpen X} (i : T <= S) :
    Quiver.Hom (voidPair X T) (voidPair X S) :=
  openInclusionPairMap (TopCat.of (ComplexPoint X))
    (Opens.infLELeft S (voidOpen X)) (Opens.infLELeft T (voidOpen X))
    (homOfLE i) (homOfLE (inf_le_inf i (le_refl (voidOpen X))))

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4800 in
/-- The comparison uses the same rational injective resolution on every open. -/
def voidSingular (S : PatchOpen X) (n : Nat) :
    AddEquiv (voidClass X S n) (RelativeCohomology Rat (voidPair X S) n) := by
  let Y := TopCat.of (ComplexPoint X)
  letI : forall V : Opens (ComplexPoint X), ParacompactSpace V := openParacompactSpace X
  let e := @relHAddEquivSupportedSectionsHomology Y (voidOpen X) S (voidOpen X)
    (inf_eq_right.mpr (void_le X S)) inferInstance (constantRat X)
    (ambientRationalInjectiveComplex X) (ambientRationalInjectiveComplex_isKInjective X)
    (ambientRationalInjectiveSingleAugmentation X)
    (ambientRationalInjectiveSingleAugmentation_quasiIso X) n
  exact e.trans
    ((supportedSingularInjectiveHomologyIso Y (exists_contractibleOpen_le X)
      (voidOpen X) S n).addCommGroupIsoToAddEquiv.symm.trans
      (supportedRationalSingularSectionCohomologyEquivRelative Y (voidOpen X) S n))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5100 in
theorem voidSingular_natural {S T : PatchOpen X} (i : T <= S) (n : Nat)
    (a : voidClass X S n) :
    voidSingular X T n (CategoryTheory.Sheaf.relH.restrict (constantRat X)
      (voidIn X S) (voidIn X T) (homOfLE le_rfl) (homOfLE i) (Subsingleton.elim _ _) n a) =
      relativeCohomologyMap Rat n (voidMap X i) (voidSingular X S n a) := by
  let Y := TopCat.of (ComplexPoint X)
  let E := voidOpen X
  let h := le_refl E
  let _ : forall V : Opens (ComplexPoint X), ParacompactSpace V := openParacompactSpace X
  let z := @relHAddEquivSupportedSectionsHomology Y E S E (inf_eq_right.mpr (void_le X S))
    inferInstance (constantRat X) (ambientRationalInjectiveComplex X)
    (ambientRationalInjectiveComplex_isKInjective X) (ambientRationalInjectiveSingleAugmentation X)
    (ambientRationalInjectiveSingleAugmentation_quasiIso X) n a
  have inj := @relHAddEquivSupportedSectionsHomology_restrict Y E S E E T E
    (inf_eq_right.mpr (void_le X S)) (inf_eq_right.mpr (void_le X T)) h i h inferInstance
    (constantRat X) (ambientRationalInjectiveComplex X) (ambientRationalInjectiveComplex_isKInjective X)
    (ambientRationalInjectiveSingleAugmentation X)
    (ambientRationalInjectiveSingleAugmentation_quasiIso X) n a
  let e := (supportedSingularInjectiveHomologyIso Y (exists_contractibleOpen_le X)
    E T n).addCommGroupIsoToAddEquiv.symm
  let v := supportedRationalSingularSectionCohomologyEquivRelative Y E T n
  have hs := inverseComparison_rectangle Y (exists_contractibleOpen_le X) h i (n : Int) z
  refine (congrArg v ((congrArg e inj).trans hs)).trans ?_
  exact singularRectangle_relative Y h i n
    ((supportedSingularInjectiveHomologyIso Y (exists_contractibleOpen_le X)
      E S n).addCommGroupIsoToAddEquiv.symm z)

end
end LegendreTensor.Hodge
