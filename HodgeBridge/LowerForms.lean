/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import AnalyticSequence

/-!
# The quotient of the holomorphic de Rham complex below the filtration
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : Over (Spec (CommRingCat.of Complex))) [IsIntegral X.left] [Smooth X.hom]
    (p : Nat)

local macro "quotientArrow" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.cokernel "\u03c0")

/-- The complex of forms in degrees strictly below p. -/
def lowerForms : AnalyticComplex X :=
  cokernel (hodgeFilteredDeRhamInclusion X p)

def lowerProjection : Quiver.Hom (holomorphicDeRhamComplexInt X) (lowerForms X p) :=
  quotientArrow (hodgeFilteredDeRhamInclusion X p)

theorem filtered_low_zero (j : Int) (low : j < p) :
    IsZero ((hodgeFilteredDeRhamComplex X p).X j) := by
  apply HomologicalComplex.isZero_stupidTrunc_X
  intro i
  rw [ComplexShape.embeddingUpIntGE_f]
  omega

theorem filtered_high_iso (j : Int) (high : (p : Int) <= j) :
    IsIso ((hodgeFilteredDeRhamInclusion X p).f j) := by
  have h : (ComplexShape.embeddingUpIntGE (p : Int)).f (j-p).toNat = j := by
    rw [ComplexShape.embeddingUpIntGE_f]
    omega
  unfold hodgeFilteredDeRhamInclusion
  rw [HomologicalComplex.stupidTruncInclusion_f _ _ h]
  exact (HomologicalComplex.stupidTruncXIso (holomorphicDeRhamComplexInt X)
    (ComplexShape.embeddingUpIntGE p) h).isIso_hom

theorem filtered_mono : Mono (hodgeFilteredDeRhamInclusion X p) := by
  apply HomologicalComplex.mono_of_mono_f
  intro j
  rcases lt_or_ge j (p : Int) with low | high
  next => exact (filtered_low_zero X p j low).mono _
  next =>
    have := filtered_high_iso X p j high
    infer_instance

theorem lower_zero :
    CategoryStruct.comp (hodgeFilteredDeRhamInclusion X p) (lowerProjection X p) = 0 :=
  cokernel.condition _

theorem lower_exact :
    (ShortComplex.mk (hodgeFilteredDeRhamInclusion X p)
      (lowerProjection X p) (lower_zero X p)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (filtered_mono X p) ?_
  next => exact ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  next =>
    exact inferInstanceAs (Epi (quotientArrow (hodgeFilteredDeRhamInclusion X p)))

theorem low_projection_iso (j : Int) (low : j < p) :
    IsIso ((lowerProjection X p).f j) := by
  have se := (lower_exact X p).map_of_exact
    (HomologicalComplex.eval (AnalyticAdditiveSheaf X) (ComplexShape.up Int) j)
  exact se.isIso_g_iff.mpr (filtered_low_zero X p j low)

theorem lower_high_zero (j : Int) (high : (p : Int) <= j) :
    IsZero ((lowerForms X p).X j) := by
  have se := (lower_exact X p).map_of_exact
    (HomologicalComplex.eval (AnalyticAdditiveSheaf X) (ComplexShape.up Int) j)
  exact se.isIso_f_iff.mp (filtered_high_iso X p j high)

theorem lower_negative (j : Int) (neg : j < 0) :
    IsZero ((lowerForms X p).X j) := by
  have iso := low_projection_iso X p j (by omega)
  exact ((holomorphicDeRhamComplexInt X).isZero_of_isStrictlyGE 0 j neg).of_iso
    (asIso ((lowerProjection X p).f j)).symm

theorem lower_one (j : Int) (ne : Not (j = 0)) :
    IsZero ((lowerForms X 1).X j) := by
  rcases lt_or_ge j 0 with neg | pos
  next => exact lower_negative X 1 j neg
  next => exact lower_high_zero X 1 j (by omega)

/-- Exactness on the actual hypercohomology groups. This uses a
short exact sequence of complexes before taking cohomology. -/
theorem lower_kernel_iff (n : Int) (a : DeRhamHypercohomology X n) :
    hypercohomologyMap X (lowerProjection X p) n a = 0 <->
      Exists fun b => filteredToDeRhamCohomology X p n b = a := by
  constructor
  next => exact hyper_exact X _ _ (lower_exact X p) n a
  next =>
    intro lifted
    refine Exists.elim lifted fun b hb => ?_
    rw [<- hb, filteredToDeRhamCohomology, <- hypercohomologyMap_comp_apply,
      lower_zero, hypercohomologyMap_zero, AddMonoidHom.zero_apply]

end
end LegendreTensor.Hodge
