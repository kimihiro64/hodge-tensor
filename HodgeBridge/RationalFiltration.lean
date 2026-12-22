/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FilteredSlots

/-!
# Rational comparison and the conjugate filtration test
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom]

section
attribute [local implicit_reducible] TopCat.Sheaf

omit [IsIntegral X.left] [Smooth X.hom] in
private theorem fixedSheaf :
    CategoryStruct.comp (fieldToComplexConstantSheaf Rat X) (conjConstantComplexSheaf X) =
      fieldToComplexConstantSheaf Rat X := by
  let L := TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))
  let a := AddCommGrpCat.ofHom (algebraMap Rat Complex).toAddMonoidHom
  let b := AddCommGrpCat.ofHom (starRingEnd Complex).toAddMonoidHom
  have h : CategoryStruct.comp a b = a := by
    ext r
    change starRingEnd Complex (algebraMap Rat Complex r) = algebraMap Rat Complex r
    simp
  change CategoryStruct.comp (L.map a) (L.map b) = L.map a
  rw [<- CategoryTheory.Functor.map_comp, h]

omit [IsIntegral X.left] [Smooth X.hom] in
private theorem fixedComplex :
    CategoryStruct.comp (fieldToComplexConstantSheafComplexInt Rat X)
      (conjConstantComplexSheafComplexInt X) = fieldToComplexConstantSheafComplexInt Rat X := by
  rw [fieldToComplexConstantSheafComplexInt, conjConstantComplexSheafComplexInt,
    <- HomologicalComplex.extendMap_comp, conjConstantComplexComplex,
    <- CategoryTheory.Functor.map_comp, fixedSheaf]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2400000 in
theorem comparison_fixed (n : Nat) (v : AmbientClass X n) :
    deRhamConj X n (fieldToDeRhamCohomologyLinear Rat X n v) =
      fieldToDeRhamCohomologyLinear Rat X n v := by
  let a := (hypercohomologyAddEquivConstantCohomology Rat X n).symm v
  let i := fieldToComplexConstantSheafComplexInt Rat X
  let E := complexConstantCohomologyDeRhamAddEquiv X (n : Int)
  have eq : fieldToDeRhamCohomologyLinear Rat X n v =
      E (hypercohomologyMap X i n a) := by
    change hypercohomologyMap X (fieldToHolomorphicDeRhamComplexInt Rat X) n a = _
    rw [fieldToHolomorphicDeRhamComplexInt, hypercohomologyMap_comp_apply]
    rfl
  rw [eq, deRhamConj_apply, AddEquiv.symm_apply_apply,
    <- hypercohomologyMap_comp_apply, fixedComplex]

end

/-- The rational comparison is fixed, so one lift supplies both
membership proofs in bidegree (p,p). -/
theorem hodge_mem_iff_single (p : Nat) (v : AmbientClass X (2*p)) :
    Membership.mem (hodgeClasses Rat X p) v <->
      Exists fun s : FilteredSource X p =>
        filteredToDeRhamCohomology X p (2*p : Nat) s =
          fieldToDeRhamCohomologyLinear Rat X (2*p) v := by
  refine Iff.intro (fun h => h.1) (fun h => And.intro h ?_)
  refine Exists.elim h fun s hs => Exists.intro s ?_
  exact hs.trans (comparison_fixed X (2*p) v).symm

/-- The two inputs need not agree. Their images do. -/
theorem pair_diagonal (p : Nat) (v : hodgeClasses Rat X p) (s t : FilteredSource X p)
    (h : filteredPair X p v s t) : filteredOutput X p s t = filteredOutput X p s s := by
  apply Prod.ext
  next => rfl
  exact h.2.trans ((comparison_fixed X (2*p) v.val).trans h.1.symm)

end
end LegendreTensor.Hodge
