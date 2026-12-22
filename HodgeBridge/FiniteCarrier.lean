/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CommonLifts

/-!
# Finite carriers of rational homology classes on open complements
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

local macro "projectH" : term =>
  return Lean.mkIdent (Lean.Name.str `HomologicalComplex "homology\u03c0")
local macro "projectHNat" : term =>
  return Lean.mkIdent (Lean.Name.str `HomologicalComplex "homology\u03c0_naturality")
local macro "simplexIn" : term =>
  return Lean.mkIdent (Lean.Name.str `SSet "\u03b9ChainComplex")
local macro "simplexMap" : term =>
  return Lean.mkIdent (Lean.Name.str `SSet "\u03b9_chainComplexMap_f")

variable {Y : TopCat.{0}}

/-- Start at U and add the opens with the selected labels. -/
def addPatches {I : Type} (U : Opens Y) (V : I -> Opens Y) (s : Finset I) : Opens Y :=
  Max.max U (s.sup V)

theorem patches_le {I : Type} {U R : Opens Y} {V : I -> Opens Y}
    (hu : U <= R) (hv : forall i, V i <= R) (s : Finset I) : addPatches U V s <= R :=
  sup_le hu (Finset.sup_le (fun i _ => hv i))

private abbrev chainsOn (R : Opens Y) :=
  SingularChainComplex Rat ((Opens.toTopCat Y).obj R)

private abbrev includeChains {U R : Opens Y} (le : U <= R) :
    Quiver.Hom (chainsOn U) (chainsOn R) :=
  rationalChains.map (TopCat.toSSet.map ((Opens.toTopCat Y).map (homOfLE le)))

private theorem include_comp {U V R : Opens Y} (h : U <= V) (k : V <= R) :
    CategoryStruct.comp (includeChains h) (includeChains k) = includeChains (h.trans k) := by
  unfold includeChains
  rw [<- homOfLE_comp h k, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  rfl

private theorem include_mono {U R : Opens Y} (h : U <= R) (n : Nat) :
    Mono ((includeChains h).f n) := by
  let j := (Opens.toTopCat Y).map (homOfLE h)
  have inj : Mono j := (TopCat.mono_iff_injective _).mpr (fun _ _ e =>
    Subtype.ext (congrArg (fun x : R => x.val) e))
  have mon := TopCat.toSSet.map_mono j
  have mono : Mono (includeChains h) := rationalChains_monos _ _ (TopCat.toSSet.map j)
  exact (HomologicalComplex.eval (ModuleCat Rat) (ComplexShape.down Nat) n).map_mono
    (includeChains h)

private theorem lift_chain {U R : Opens Y} (h : U <= R) (n : Nat) (x : (chainsOn R).cycles n)
    (y : (chainsOn U).X n)
    (e : ((includeChains h).f n).hom y = ((chainsOn R).iCycles n).hom x) :
    Exists fun w => openHomologyMap n h w = (projectH (chainsOn R) n).hom x := by
  let f := includeChains h
  let C := chainsOn U
  let D := chainsOn R
  let j := (ComplexShape.down Nat).next n
  let g := ModuleCat.ofHom (LinearMap.toSpanSingleton Rat (C.X n) y)
  let a := ModuleCat.ofHom (LinearMap.toSpanSingleton Rat (D.cycles n) x)
  have comm : CategoryStruct.comp g (f.f n) = CategoryStruct.comp a (D.iCycles n) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change (f.f n).hom (HSMul.hSMul t y) = (D.iCycles n).hom (HSMul.hSMul t x)
    rw [map_smul, map_smul, e]
  have closed : CategoryStruct.comp g (C.d n j) = 0 := by
    have mono : Mono (f.f j) := include_mono h _
    apply (cancel_mono (f.f j)).mp
    rw [Category.assoc, <- f.comm, <- Category.assoc, comm, Category.assoc,
      HomologicalComplex.iCycles_d, comp_zero, zero_comp]
  let b := C.liftCycles g j rfl closed
  have eq : CategoryStruct.comp b (HomologicalComplex.cyclesMap f n) = a := by
    apply (cancel_mono (D.iCycles n)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, <- Category.assoc]
    exact (congrArg (fun z => CategoryStruct.comp z (f.f n))
      (C.liftCycles_i g j rfl closed)).trans comm
  have ev : a.hom 1 = x := one_smul Rat x
  have nat := projectHNat f n
  have final : CategoryStruct.comp (CategoryStruct.comp b (projectH C n))
      (HomologicalComplex.homologyMap f n) = CategoryStruct.comp a (projectH D n) := by
    rw [Category.assoc, nat, <- Category.assoc, eq]
  refine Exists.intro ((CategoryStruct.comp b (projectH C n)).hom 1) ?_
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom final) 1).trans
    (congrArg (projectH D n).hom ev)

variable {I : Type} {R U : Opens Y} {V : I -> Opens Y}

private theorem compact_patches (cover : forall y, Membership.mem R y ->
    Membership.mem U y \/ Exists fun i => Membership.mem (V i) y)
    (K : Set Y) (compact : IsCompact K) (inside : K <= (R : Set Y)) :
    Exists fun s : Finset I => K <= (addPatches U V s : Set Y) := by
  have rest : IsCompact (Min.min K (Compl.compl (U : Set Y))) :=
    compact.inter_right U.isOpen.isClosed_compl
  have sub : Min.min K (Compl.compl (U : Set Y)) <= Set.iUnion (fun i => (V i : Set Y)) := by
    intro y hy
    exact Set.mem_iUnion.mpr ((cover y (inside hy.1)).resolve_left hy.2)
  refine Exists.elim (rest.elim_finite_subcover (fun i => (V i : Set Y))
    (fun i => (V i).isOpen) sub) fun s hs => Exists.intro s ?_
  intro y hy
  by_cases h : Membership.mem U y
  next => exact Or.inl h
  refine Exists.elim (Set.mem_iUnion.mp (hs (And.intro hy h))) fun i hi => ?_
  refine Exists.elim (Set.mem_iUnion.mp hi) fun mem e => ?_
  exact Or.inr ((Finset.le_sup (f := V) mem) e)

private theorem from_simplex (hu : U <= R) (hv : forall i, V i <= R)
    (cover : forall y, Membership.mem R y ->
      Membership.mem U y \/ Exists fun i => Membership.mem (V i) y)
    (n : Nat) (x : (TopCat.toSSet.obj ((Opens.toTopCat Y).obj R)).obj
      (Opposite.op (SimplexCategory.mk n))) :
    Exists fun s : Finset I =>
    Exists fun z => (TopCat.toSSet.map ((Opens.toTopCat Y).map
      (homOfLE (patches_le hu hv s)))).app (Opposite.op (SimplexCategory.mk n)) z = x := by
  let m := Opposite.op (SimplexCategory.mk n)
  let f := ((Opens.toTopCat Y).obj R).toSSetObjEquiv m x
  have comp : Continuous (fun t => (f t).val) := continuous_subtype_val.comp f.continuous
  let K := Set.range fun t => (f t).val
  have sub : K <= (R : Set Y) := Set.range_subset_iff.mpr (fun t => (f t).property)
  refine Exists.elim (compact_patches cover K (isCompact_range comp) sub) fun s hs => ?_
  let g := ContinuousMap.mk (fun t => (Subtype.mk (f t).val
    (show Membership.mem (addPatches U V s) (f t).val from hs (Exists.intro t rfl))))
    (comp.subtype_mk _)
  let W := (Opens.toTopCat Y).obj (addPatches U V s)
  refine Exists.intro s (Exists.intro ((W.toSSetObjEquiv m).symm g) ?_)
  apply (((Opens.toTopCat Y).obj R).toSSetObjEquiv m).injective
  ext t
  rfl

private theorem widen_chain (hu : U <= R) (hv : forall i, V i <= R)
    (n : Nat) {s t : Finset I} (le : s <= t) (x : (chainsOn R).X n)
    (mem : Membership.mem (LinearMap.range ((includeChains (patches_le hu hv s)).f n).hom) x) :
    Membership.mem (LinearMap.range ((includeChains (patches_le hu hv t)).f n).hom) x := by
  have h : addPatches U V s <= addPatches U V t :=
    sup_le_sup le_rfl (Finset.sup_le (fun _ hi => Finset.le_sup (le hi)))
  refine Exists.elim mem fun y hy =>
    Exists.intro (((includeChains h).f n).hom y) ?_
  have eq := congrArg (fun f => HomologicalComplex.Hom.f f n)
    (include_comp h (patches_le hu hv t))
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) y).trans hy

private def finiteChains (hu : U <= R) (hv : forall i, V i <= R) (n : Nat) :
    Submodule Rat ((chainsOn R).X n) where
  carrier := {x | Exists fun s : Finset I =>
    Membership.mem (LinearMap.range ((includeChains (patches_le hu hv s)).f n).hom) x}
  zero_mem' := Exists.intro (Bot.bot : Finset I) (Submodule.zero_mem _)
  add_mem' := by
    classical
    intro x y hx hy
    refine Exists.elim hx fun s hs => Exists.elim hy fun t ht =>
      Exists.intro (Max.max s t) ?_
    exact Submodule.add_mem _ (widen_chain hu hv n le_sup_left x hs)
      (widen_chain hu hv n le_sup_right y ht)
  smul_mem' := by
    intro a x hx
    exact Exists.elim hx fun s hs => Exists.intro s (Submodule.smul_mem _ a hs)

set_option maxHeartbeats 1200000 in
private theorem finiteChains_all (hu : U <= R) (hv : forall i, V i <= R)
    (cover : forall y, Membership.mem R y ->
      Membership.mem U y \/ Exists fun i => Membership.mem (V i) y)
    (n : Nat) (x : (chainsOn R).X n) : Membership.mem (finiteChains hu hv n) x := by
  let L := finiteChains hu hv n
  let S := TopCat.toSSet.obj ((Opens.toTopCat Y).obj R)
  let B := ModuleCat.of Rat Rat
  let q := ModuleCat.ofHom L.mkQ
  have zero : q = 0 := by
    apply SSet.chainComplex_hom_ext (X := S) (R := B) (n := n)
    intro y
    refine Exists.elim (from_simplex hu hv cover n y) fun s hs => Exists.elim hs fun z hz => ?_
    let j := TopCat.toSSet.map ((Opens.toTopCat Y).map (homOfLE (patches_le hu hv s)))
    let A := TopCat.toSSet.obj ((Opens.toTopCat Y).obj (addPatches U V s))
    have eq : CategoryStruct.comp (simplexIn A (R := B) z)
        ((includeChains (patches_le hu hv s)).f n) = simplexIn S (R := B) y := by
      subst y
      exact simplexMap A S j B z
    erw [<- eq, Category.assoc, comp_zero]
    have kill : CategoryStruct.comp ((includeChains (patches_le hu hv s)).f n) q = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply (Submodule.Quotient.mk_eq_zero L).mpr
      exact Exists.intro s (Exists.intro a rfl)
    erw [kill, comp_zero]
  exact (Submodule.Quotient.mk_eq_zero L).mp
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom zero) x)

/-- A class on the union comes from finitely many pieces and the base
open. The union may be noncompact and the original cover arbitrary. -/
theorem finite_open_carrier (hu : U <= R) (hv : forall i, V i <= R)
    (cover : forall y, Membership.mem R y ->
      Membership.mem U y \/ Exists fun i => Membership.mem (V i) y)
    (n : Nat) (x : Homology Rat ((Opens.toTopCat Y).obj R) n) :
    Exists fun s : Finset I => Exists fun z => openHomologyMap n (patches_le hu hv s) z = x := by
  have onto := (ModuleCat.epi_iff_surjective (projectH (chainsOn R) n)).mp (by infer_instance)
  refine Exists.elim (onto x) fun a ha => ?_
  refine Exists.elim (finiteChains_all hu hv cover n (((chainsOn R).iCycles n).hom a))
    fun s hs => Exists.elim hs fun y hy => ?_
  refine Exists.elim (lift_chain (patches_le hu hv s) n a y hy) fun w hw => ?_
  exact Exists.intro s (Exists.intro w (hw.trans ha))

end
end LegendreTensor.Hodge
