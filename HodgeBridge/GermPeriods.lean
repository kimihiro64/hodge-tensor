/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify
import ReducedPeriods

/-!
# The rational ambiguity of a degree-zero analytic germ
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


/-- The pinned rational complex has the ordinary constant sheaf at zero. -/
def rationalZeroIso :
    Iso ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
      AddCommGrpCat).obj ((CategoryTheory.Functor.const _).obj (AddCommGrpCat.of Rat)))
    ((constantFieldSheafComplexInt Rat X).X 0) :=
  let ev := HomologicalComplex.eval (AnalyticAdditiveSheaf X) (ComplexShape.up Int) 0
  (Iso.trans (ev.mapIso (constantFieldSheafComplexIntIsoSingle Rat X))
    (HomologicalComplex.singleObjXSelf (ComplexShape.up Int) 0 _)).symm

abbrev rationalRaw : TopCat.Presheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) :=
  (CategoryTheory.Functor.const _).obj (AddCommGrpCat.of Rat)

def rationalGerms : Quiver.Hom (rationalRaw X) ((constantFieldSheafComplexInt Rat X).X 0).obj :=
  CategoryStruct.comp
    (CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
      (rationalRaw X))
    ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat).map
      (rationalZeroIso X).hom)

theorem rationalGerms_iso (x : ComplexPoint X) :
    IsIso ((stalkFunctor (X := TopCat.of (ComplexPoint X)) AddCommGrpCat x).map (rationalGerms X)) := by
  have h := stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat (rationalRaw X)
  unfold rationalGerms
  erw [CategoryTheory.Functor.map_comp]
  infer_instance

variable [IsIntegral X.left] [Smooth X.hom] (p : Nat)

abbrev lowSections : TopCat.Presheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) :=
  ((lowerForms X p).X 0).obj

def rationalSections : Quiver.Hom (rationalRaw X) (lowSections X p) :=
  CategoryStruct.comp (rationalGerms X) ((compareLow X p).f 0).hom

def reduceGerm (x : ComplexPoint X) :=
  (stalkFunctor (X := TopCat.of (ComplexPoint X)) AddCommGrpCat x).map ((modConstants X p).f 0).hom

def rationalGerm (x : ComplexPoint X) (q : Rat) : (lowSections X p).stalk x :=
  (stalkFunctor (X := TopCat.of (ComplexPoint X)) AddCommGrpCat x).map (rationalSections X p)
    ((rationalRaw X).germ Top.top x (Set.mem_univ x) q)

theorem rational_as_germ (x : ComplexPoint X) (q : Rat)
    (V : Opens (TopCat.of (ComplexPoint X))) (hx : Membership.mem V x) :
    rationalGerm X p x q =
      (lowSections X p).germ V x hx ((rationalSections X p).app (Opposite.op V) q) := by
  have e : (rationalRaw X).germ V x hx q =
      (rationalRaw X).germ Top.top x (Set.mem_univ x) q :=
    (rationalRaw X).germ_res_apply (homOfLE le_top) x hx q
  unfold rationalGerm
  rw [<- e, stalkFunctor_map_germ_apply]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
/-- In every positive codimension the kernel is exactly the
rational constants. No assumption on connectedness is needed. -/
theorem reduce_germ_zero (hp : 0 < p) (x : ComplexPoint X)
    (u : (lowSections X p).stalk x) :
    reduceGerm X p x u = 0 <-> Exists fun q : Rat => rationalGerm X p x q = u := by
  let ev := HomologicalComplex.eval (AnalyticAdditiveSheaf X) (ComplexShape.up Int) 0
  have se := (reduced_exact X p hp).map_of_exact ev
  have ex := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp se.exact x
  have exactAt := (ShortComplex.ab_exact_iff_function_exact _).mp ex
  let S := stalkFunctor (X := TopCat.of (ComplexPoint X)) AddCommGrpCat x
  have eq : reduceGerm X p x u = 0 <->
      Exists fun b => S.map ((compareLow X p).f 0).hom b = u := exactAt u
  rw [eq]
  constructor
  next =>
    intro h
    have iso := rationalGerms_iso X x
    refine Exists.elim h fun b hb =>
      Exists.elim ((ConcreteCategory.bijective_of_isIso (S.map (rationalGerms X))).2 b)
        fun c hc => ?_
    refine Exists.elim ((rationalRaw X).exists_germ_eq c) fun V hv =>
      Exists.elim hv fun hx ht => Exists.elim ht fun q hq => Exists.intro q ?_
    have e : (rationalRaw X).germ Top.top x (Set.mem_univ x) q = c :=
      ((rationalRaw X).germ_res_apply (homOfLE le_top) x hx q).symm.trans hq
    unfold rationalGerm rationalSections
    erw [e, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    exact (congrArg (fun t => S.map ((compareLow X p).f 0).hom t) hc).trans hb
  next =>
    intro h
    refine Exists.elim h fun q hq =>
      Exists.intro (S.map (rationalGerms X)
        ((rationalRaw X).germ Top.top x (Set.mem_univ x) q)) ?_
    unfold rationalGerm rationalSections at hq
    erw [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] at hq
    exact hq

end
end LegendreTensor.Hodge
