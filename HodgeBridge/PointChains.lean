/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.HomologyZeroNaturality
import OverlapBoundary

/-!
# Balanced integral point data for the terminal overlap
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

local macro "projectH" : term =>
  return Lean.mkIdent (Lean.Name.str `HomologicalComplex "homology\u03c0")
local macro "simplexIn" : term =>
  return Lean.mkIdent (Lean.Name.str `SSet "\u03b9ChainComplex")

local macro "augmented" : term =>
  return Lean.mkIdent (Lean.Name.str `SSet
    "liftCycles_\u03b9ChainComplex_homology\u03c0_homology\u2080\u03b5")
local macro "augNat" : term =>
  return Lean.mkIdent (Lean.Name.str `TopCat "singularHomology\u2080\u03b5_naturality")
local macro "degreeZeroAug" : term =>
  return Lean.mkIdent (Lean.Name.str `TopCat "singularHomology\u2080\u03b5")

variable (Y : TopCat.{0})

private abbrev zeroChains := (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of Rat Rat)

private def vertex (y : Y) :=
  (Y.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 0))).symm (ContinuousMap.const _ y)

/-- The zeroth homology class of an actual point. -/
def pointH (y : Y) : Homology Rat Y 0 :=
  let K := zeroChains Y
  let i := simplexIn (TopCat.toSSet.obj Y) (R := ModuleCat.of Rat Rat) (vertex Y y)
  (projectH K 0).hom ((K.liftCycles i 0 (by simp) (by simp)).hom 1)

/-- Sum of the coefficients of any representative in degree zero. -/
def totalH : Module.Dual Rat (Homology Rat Y 0) :=
  ModuleCat.Hom.hom (degreeZeroAug Y (ModuleCat.of Rat Rat))

theorem point_total (y : Y) : totalH Y (pointH Y y) = 1 := by
  have h := augmented (TopCat.toSSet.obj Y) (ModuleCat.of Rat Rat) (vertex Y y)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) 1

theorem total_natural {Z : TopCat.{0}} (f : Quiver.Hom Y Z) (a : Homology Rat Y 0) :
    totalH Z (homologyMap Rat 0 f a) = totalH Y a :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (augNat f (ModuleCat.of Rat Rat))) a

private theorem all_vertices
    (x : (TopCat.toSSet.obj Y).obj (Opposite.op (SimplexCategory.mk 0))) :
    Exists fun y => x = vertex Y y := by
  let e := Y.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 0))
  let t : Convexity.StdSimplex Real (Fin 1) := Classical.choice inferInstance
  refine Exists.intro (e x t) (e.injective ?_)
  change e x = e (e.symm (ContinuousMap.const _ (e x t)))
  rw [Equiv.apply_symm_apply]
  ext u
  exact congrArg (e x) (Subsingleton.elim u t)

set_option maxHeartbeats 1000000 in
theorem point_span (a : Homology Rat Y 0) :
    Membership.mem (Submodule.span Rat (Set.range (pointH Y))) a := by
  let L := Submodule.span Rat (Set.range (pointH Y))
  let q := ModuleCat.ofHom L.mkQ
  let K := zeroChains Y
  let e := SSet.chainComplexXZeroIsoCyclesZero K
  let S := TopCat.toSSet.obj Y
  let B := ModuleCat.of Rat Rat
  have zero : q = 0 := by
    apply (cancel_epi (projectH K 0)).mp
    apply (cancel_epi e.hom).mp
    apply SSet.chainComplex_hom_ext (X := S) (R := B) (n := 0)
    intro x
    refine Exists.elim (all_vertices Y x) fun y hy => ?_
    subst x
    let i := simplexIn S (R := B) (vertex Y y)
    have l : CategoryStruct.comp i e.hom = K.liftCycles i 0 (by simp) (by simp) := by
      apply (cancel_mono (K.iCycles 0)).mp
      rw [Category.assoc, HomologicalComplex.liftCycles_i]
      exact (congrArg (CategoryStruct.comp i) e.hom_inv_id).trans (Category.comp_id i)
    have kill : CategoryStruct.comp (K.liftCycles i 0 (by simp) (by simp))
        (CategoryStruct.comp (projectH K 0) q) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      let j := K.liftCycles i 0 (by simp) (by simp)
      change L.mkQ ((projectH K 0).hom (j.hom r)) = 0
      apply (Submodule.Quotient.mk_eq_zero L).mpr
      have gen : Membership.mem L (pointH Y y) :=
        Submodule.subset_span (Exists.intro y rfl)
      have eq : j.hom r = HSMul.hSMul r (j.hom 1) := by
        rw [<- map_smul, smul_eq_mul, mul_one]
      rw [eq, map_smul]
      exact L.smul_mem r gen
    change CategoryStruct.comp i (CategoryStruct.comp e.hom
      (CategoryStruct.comp (projectH K 0) q)) = _
    erw [<- Category.assoc, l, kill, comp_zero]
  exact (Submodule.Quotient.mk_eq_zero L).mp
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom zero) a)

/-- A single positive denominator clears all point coefficients. -/
theorem integral_points (a : Homology Rat Y 0) :
    Exists fun I : Type => Exists fun it : Fintype I =>
    letI := it
    Exists fun y : I -> Y => Function.Injective (fun i => pointH Y (y i)) /\
    Exists fun D : Nat => 0 < D /\ Exists fun z : I -> Int =>
      Finset.univ.sum (fun i => HSMul.hSMul (z i : Rat) (pointH Y (y i))) =
        HSMul.hSMul (D : Rat) a := by
  classical
  refine Exists.elim (Submodule.mem_span_finite_of_mem_span (point_span Y a)) fun s hs => ?_
  have pick : forall i : s, Exists fun y => pointH Y y = i.val := fun i => hs.1 i.property
  choose y hy using pick
  have inj : Function.Injective (fun i => pointH Y (y i)) := by
    intro i j eq
    exact Subtype.ext ((hy i).symm.trans (eq.trans (hy j)))
  have mem : Membership.mem (Submodule.span Rat (Set.range (fun i => pointH Y (y i)))) a := by
    apply Submodule.span_mono _ hs.2
    intro x hx
    exact Exists.intro (Subtype.mk x hx) (hy _)
  refine Exists.elim ((Submodule.mem_span_range_iff_exists_fun Rat).mp mem) fun c hc => ?_
  let D := Finset.univ.prod (fun i => (c i).den)
  have pos : 0 < D := Finset.prod_pos fun i _ => Rat.den_pos _
  have clear (i : s) : Exists fun z : Int => (z : Rat) = (D : Rat) * c i := by
    have dv : Dvd.dvd (c i).den D :=
      Finset.dvd_prod_of_mem (fun j => (c j).den) (Finset.mem_univ i)
    refine Exists.elim dv fun t ht => Exists.intro ((t : Int) * (c i).num) ?_
    rw [Int.cast_mul, Int.cast_natCast, ht, Nat.cast_mul, mul_comm ((c i).den : Rat),
      mul_assoc, Rat.den_mul_eq_num]
  choose z hz using clear
  refine Exists.intro s (Exists.intro inferInstance
    (Exists.intro y (And.intro inj (Exists.intro D (And.intro pos (Exists.intro z ?_))))))
  rw [<- hc, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz, mul_smul]

/-- The signed weights cancel but their evaluation after clearing
returns exactly the denominator. No size bound on the denominator
is assumed. -/
def balancedPoints (a : Homology Rat Y 0) (F : Module.Dual Rat (Homology Rat Y 0)) : Prop :=
  Exists fun I : Type => Exists fun it : Fintype I =>
  letI := it
  Exists fun y : I -> Y => Function.Injective (fun i => pointH Y (y i)) /\
  Exists fun D : Nat => 0 < D /\ Exists fun z : I -> Int =>
    Finset.univ.sum z = 0 /\
    Finset.univ.sum (fun i => HSMul.hSMul (z i : Rat) (pointH Y (y i))) =
      HSMul.hSMul (D : Rat) a /\
    Finset.univ.sum (fun i => (z i : Rat) * F (pointH Y (y i))) = D

theorem balanced_points (a : Homology Rat Y 0) (F : Module.Dual Rat (Homology Rat Y 0))
    (aug : totalH Y a = 0) (one : F a = 1) : balancedPoints Y a F := by
  refine Exists.elim (integral_points Y a) fun I hi => Exists.elim hi fun it h => ?_
  let inst : Fintype I := it
  refine Exists.elim h fun y hy => Exists.elim hy.2 fun D hd => Exists.elim hd.2 fun z hz => ?_
  refine Exists.intro I (Exists.intro it (Exists.intro y (And.intro hy.1
    (Exists.intro D (And.intro hd.1 (Exists.intro z (And.intro ?_ (And.intro hz ?_))))))))
  next =>
    have eq := congrArg (totalH Y) hz
    simp only [map_sum, map_smul, point_total, smul_eq_mul, mul_one, aug, mul_zero] at eq
    exact_mod_cast eq
  next =>
    have eq := congrArg F hz
    simpa only [map_sum, map_smul, smul_eq_mul, one, mul_one] using eq

end
end LegendreTensor.Hodge
