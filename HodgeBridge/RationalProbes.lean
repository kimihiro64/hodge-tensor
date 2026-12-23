/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ConstantAxis
import Mathlib.Algebra.Category.Grp.Injective

/-!
# The shared rational normalization for readings of complex constants
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HomologicalComplex TopologicalSpace TopCat.Presheaf

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : Over (Spec (CommRingCat.of Complex)))

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem degree_cast :
    CategoryStruct.comp (rationalZeroIso X).hom
      ((fieldToComplexConstantSheafComplexInt Rat X).f 0) =
    CategoryStruct.comp (fieldToComplexConstantSheaf Rat X) (complexZeroIso X).hom := by
  let T := TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))
  let R := T.obj (AddCommGrpCat.of Rat)
  let C := T.obj (AddCommGrpCat.of Complex)
  let e := ComplexShape.embeddingUpNat
  let I := ComplexShape.up Int
  let N := ComplexShape.up Nat
  let f := fieldToComplexConstantSheaf Rat X
  let S := HomologicalComplex.single (AnalyticAdditiveSheaf X) N 0
  change CategoryStruct.comp
      (CategoryStruct.comp (singleObjXSelf I 0 R).inv
        ((extendSingleIso e R 0 0 rfl).inv.f 0))
      ((extendMap (S.map f) e).f 0) =
    CategoryStruct.comp f (CategoryStruct.comp (singleObjXSelf I 0 C).inv
      ((extendSingleIso e C 0 0 rfl).inv.f 0))
  rw [extendSingleIso_inv_f, extendSingleIso_inv_f, extendMap_f (S.map f) e (i := 0) (i' := 0) (by rfl)]
  dsimp only [S, I, N, f, R, C]
  erw [single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

def rawRatCast : Quiver.Hom (rationalRaw X) (complexRaw X) :=
  (CategoryTheory.Functor.const _).map
    (AddCommGrpCat.ofHom (algebraMap Rat Complex).toAddMonoidHom)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
private theorem germ_cast :
    CategoryStruct.comp (rawRatCast X) (complexGerms X) =
      CategoryStruct.comp (rationalGerms X) ((fieldToComplexConstantSheafComplexInt Rat X).f 0).hom := by
  let J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X))
  let L := presheafToSheaf J AddCommGrpCat
  let R := sheafToPresheaf J AddCommGrpCat
  let eta := (sheafificationAdjunction J AddCommGrpCat).unit
  let f := rawRatCast X
  let g := (fieldToComplexConstantSheafComplexInt Rat X).f 0
  have nat : CategoryStruct.comp f (eta.app (complexRaw X)) =
      CategoryStruct.comp (eta.app (rationalRaw X)) (R.map (L.map f)) :=
    eta.naturality f
  have square : CategoryStruct.comp (L.map f) (complexZeroIso X).hom =
      CategoryStruct.comp (rationalZeroIso X).hom g := (degree_cast X).symm
  change CategoryStruct.comp f (CategoryStruct.comp (eta.app (complexRaw X))
    (R.map (complexZeroIso X).hom)) = CategoryStruct.comp
      (CategoryStruct.comp (eta.app (rationalRaw X)) (R.map (rationalZeroIso X).hom))
      (R.map g)
  rw [<- Category.assoc, nat, Category.assoc, <- R.map_comp, square, R.map_comp, Category.assoc]

variable [IsIntegral X.left] [Smooth X.hom] (p : Nat)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem section_cast :
    CategoryStruct.comp (rawRatCast X) (complexSections X p) = rationalSections X p := by
  let J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X))
  let R := sheafToPresheaf J AddCommGrpCat
  let g := (fieldToComplexConstantSheafComplexInt Rat X).f 0
  let h := CategoryStruct.comp ((constantsToHolomorphicDeRhamComplexInt X).f 0)
    ((lowerProjection X p).f 0)
  have c : (compareLow X p).f 0 = CategoryStruct.comp g h := by
    unfold compareLow fieldToHolomorphicDeRhamComplexInt
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc]
  change CategoryStruct.comp (rawRatCast X)
      (CategoryStruct.comp (complexGerms X) (R.map h)) =
    CategoryStruct.comp (rationalGerms X) (R.map ((compareLow X p).f 0))
  rw [<- Category.assoc, germ_cast, c, R.map_comp, Category.assoc]
  rfl

set_option maxHeartbeats 1200000 in
theorem axis_rat (x : ComplexPoint X) (q : Rat) :
    complexAxis X p x (q : Complex) = rationalGerm X p x q := by
  let V : Opens (TopCat.of (ComplexPoint X)) := Top.top
  let y : V := Subtype.mk x trivial
  have eq : complexSample X p V (q : Complex) =
      (rationalSections X p).app (Opposite.op V) q := by
    rw [<- section_cast]
    exact (congrArg (fun c => (complexSections X p).app (Opposite.op V) c)
      (show (q : Complex) = (rawRatCast X).app (Opposite.op V) q by
        change (q : Complex) = algebraMap Rat Complex q
        simp))
  exact (sample_complex X p V (q : Complex) y).symm.trans
    ((congrArg (fun u => sampleGerm X p V u y) eq).trans
      (rational_as_germ X p x q V trivial).symm)

set_option maxHeartbeats 1500000 in
/-- Extend a calibrated additive measurement of the complex constants
to the entire stalk, then evaluate analytic sections through that stalk. -/
theorem extend_reader (hp : 0 < p) (V : Opens (TopCat.of (ComplexPoint X))) (y : V)
    (L : LinearMap (RingHom.id Rat) Complex Real) (h : L 1 = 1) :
    Exists fun E : sampleReader X p V => calibratedAt X p V y E /\
      forall c : Complex, E (complexSample X p V c) = L c := by
  let i := complexAxis X p y.val
  have inj : Mono i := complexAxis_mono X p y.val hp
  let g := AddCommGrpCat.ofHom L.toAddMonoidHom
  let k := CategoryTheory.Injective.factorThru g i
  have value (c : Complex) : k (i c) = L c :=
    congrArg (fun a : Quiver.Hom (AddCommGrpCat.of Complex) (AddCommGrpCat.of Real) =>
      a c) (CategoryTheory.Injective.comp_factorThru g i)
  let r := (lowSections X p).germ V y.val y.property
  let E := (CategoryStruct.comp r k).hom
  refine Exists.intro E (And.intro ?_ ?_)
  next =>
    intro u q hu
    change k (sampleGerm X p V u y) = (q : Real)
    rw [hu, <- axis_rat]
    apply (value _).trans
    have eq : (q : Complex) = HSMul.hSMul q (1 : Complex) := by simp
    rw [eq, map_smul, h]
    simp
  next =>
    intro c
    change k (sampleGerm X p V (complexSample X p V c) y) = L c
    rw [sample_complex]
    exact value c

end
end LegendreTensor.Hodge
