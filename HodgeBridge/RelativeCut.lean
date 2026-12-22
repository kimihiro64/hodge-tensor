/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CommonLifts
import SupportRestriction

/-!
# Cutting a projected homology class down to one neighborhood
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

local macro "cokerProjectionNat" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.coker "\u03c0")

local macro "subIn" : term =>
  return Lean.mkIdent (Lean.Name.str `SSet.Subcomplex "\u03b9")

variable {X : TopCat.{0}}

/-- The open pair and the restriction of that pair to a neighborhood. -/
abbrev nestedPair {R U : Opens X} (h : U <= R) :=
  openInclusionPair X (homOfLE h)

abbrev cutPair (V U : Opens X) :=
  nestedPair (show Min.min V U <= V from inf_le_left)

def cutMap {R U V : Opens X} (hu : U <= R) (hv : V <= R) :
    Quiver.Hom (cutPair V U) (nestedPair hu) :=
  openInclusionPairMap X (homOfLE hu) (homOfLE inf_le_left) (homOfLE hv)
    (homOfLE inf_le_right)

private abbrev chainIncl {V W : Opens X} (le : V <= W) :=
  rationalChains.map (TopCat.toSSet.map ((Opens.toTopCat X).map (homOfLE le)))

private abbrev carriedIncl {V W : Opens X} (le : V <= W) :=
  subcomplexMap (carried_mono (X := X) (s := (V : Set X)) (t := (W : Set X)) le)

private def back (V : Opens X) :
    Quiver.Hom (rationalChains.obj (carried X (V : Set X)).toSSet)
      (rationalChains.obj (TopCat.toSSet.obj ((Opens.toTopCat X).obj V))) := by
  exact @CategoryTheory.inv _ _ _ _ (toCarried X V) (toCarried_iso X V)

private theorem go_back (V : Opens X) :
    CategoryStruct.comp (toCarried X V) (back V) = CategoryStruct.id _ := by
  have := toCarried_iso X V
  exact IsIso.hom_inv_id (toCarried X V)

private theorem back_natural {V W : Opens X} (le : V <= W) :
    CategoryStruct.comp (carriedIncl le) (back W) =
      CategoryStruct.comp (back V) (chainIncl le) := by
  have := toCarried_iso X V
  apply (cancel_epi (toCarried X V)).mp
  let i := TopCat.toSSet.map ((Opens.toTopCat X).map (homOfLE le))
  let j := SSet.Subcomplex.homOfLE (carried_mono (X := X) (s := (V : Set X))
    (t := (W : Set X)) le)
  let a := SSet.Subcomplex.toRange (intoAmbient X (V : Set X))
  let b := SSet.Subcomplex.toRange (intoAmbient X (W : Set X))
  have eq : CategoryStruct.comp a j = CategoryStruct.comp i b := by
    apply (cancel_mono (subIn (carried X (W : Set X)))).mp
    rfl
  have comm : CategoryStruct.comp (toCarried X V) (carriedIncl le) =
      CategoryStruct.comp (chainIncl le) (toCarried X W) := by
    change CategoryStruct.comp (rationalChains.map a) (rationalChains.map j) =
      CategoryStruct.comp (rationalChains.map i) (rationalChains.map b)
    erw [<- CategoryTheory.Functor.map_comp, eq, CategoryTheory.Functor.map_comp]
    rfl
  erw [<- Category.assoc, comm, Category.assoc, go_back, Category.comp_id,
    <- Category.assoc, go_back, Category.id_comp]

private theorem incl_zero {V W : Opens X} (le : V <= W) :
    CategoryStruct.comp (chainIncl le) (relativeChainProjection Rat (nestedPair le)) = 0 :=
  (relativeChainShortComplex Rat (nestedPair le)).zero

private theorem chain_natural {R U V : Opens X} (hu : U <= R) (hv : V <= R) :
    CategoryStruct.comp (relativeChainProjection Rat (cutPair V U))
        ((relativeChainFunctor Rat).map (cutMap hu hv)) =
      CategoryStruct.comp (chainIncl hv) (relativeChainProjection Rat (nestedPair hu)) :=
  ((cokerProjectionNat (ChainCategory Rat)).naturality
    ((chainPairFunctor Rat).map (cutMap hu hv))).symm

private abbrev joinIncl (V U : Opens X) :
    Quiver.Hom (rationalChains.obj
      (Max.max (carried X (V : Set X)) (carried X (U : Set X))).toSSet)
      (rationalChains.obj (carried X ((Max.max V U : Opens X) : Set X)).toSSet) :=
  subcomplexMap (sup_le (carried_mono (show (V : Set X) <= ((Max.max V U : Opens X) : Set X)
    from fun _ h => Or.inl h)) (carried_mono (show (U : Set X) <=
      ((Max.max V U : Opens X) : Set X) from fun _ h => Or.inr h)))

private abbrev smallIn {R V U : Opens X} (h : Max.max V U <= R) :=
  CategoryStruct.comp (joinIncl V U) (CategoryStruct.comp (carriedIncl h) (back R))

private theorem pushout_cut {I L R P L' R' Y D E : ChainCategory Rat}
    {i : Quiver.Hom I L} {j : Quiver.Hom I R}
    {l : Quiver.Hom L P} {r : Quiver.Hom R P} (po : IsPushout i j l r)
    (a : Quiver.Hom L L') (b : Quiver.Hom R R')
    (f : Quiver.Hom L' Y) (g : Quiver.Hom R' Y) (h : Quiver.Hom P Y)
    (hl : CategoryStruct.comp l h = CategoryStruct.comp a f)
    (hr : CategoryStruct.comp r h = CategoryStruct.comp b g)
    (q : Quiver.Hom L' D) (s : Quiver.Hom Y E) (t : Quiver.Hom D E)
    (zero : CategoryStruct.comp i (CategoryStruct.comp a q) = 0)
    (fac : CategoryStruct.comp q t = CategoryStruct.comp f s)
    (kill : CategoryStruct.comp g s = 0) :
    Exists fun cut : Quiver.Hom P D =>
      CategoryStruct.comp cut t = CategoryStruct.comp h s := by
  have comm : CategoryStruct.comp i (CategoryStruct.comp a q) =
      CategoryStruct.comp j 0 := by rw [zero, comp_zero]
  refine Exists.intro (po.desc _ _ comm) (po.hom_ext ?_ ?_)
  next =>
    rw [<- Category.assoc, po.inl_desc, <- Category.assoc, hl, Category.assoc, fac,
      Category.assoc]
  next =>
    rw [<- Category.assoc, po.inr_desc, zero_comp, <- Category.assoc, hr,
      Category.assoc, kill, comp_zero]

private abbrev projectChain {U V : Opens X} (h : U <= V) :
    Quiver.Hom (rationalChains.obj (TopCat.toSSet.obj ((Opens.toTopCat X).obj V)))
      ((relativeChainFunctor Rat).obj (nestedPair h)) :=
  relativeChainProjection Rat (nestedPair h)

private theorem kill_overlap (V U : Opens X) :
    CategoryStruct.comp (carriedIncl (show Min.min V U <= V from inf_le_left))
      (CategoryStruct.comp (back V)
        (projectChain (show Min.min V U <= V from inf_le_left))) = 0 := by
  rw [<- Category.assoc, back_natural, Category.assoc]
  exact (congrArg (fun f => CategoryStruct.comp (back (Min.min V U)) f)
    (incl_zero (show Min.min V U <= V from inf_le_left))).trans (by rw [comp_zero])

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1400000 in
-- Project the V part and erase the U part. The projected maps agree on the overlap.
private theorem cut_factor {R U V : Opens X} (hu : U <= R) (hv : V <= R) :
    Exists fun cut : Quiver.Hom
      (rationalChains.obj (Max.max (carried X (V : Set X)) (carried X (U : Set X))).toSSet)
      ((relativeChainFunctor Rat).obj (cutPair V U)) =>
    CategoryStruct.comp cut ((relativeChainFunctor Rat).map (cutMap hu hv)) =
      CategoryStruct.comp (smallIn (sup_le hv hu))
        (relativeChainProjection Rat (nestedPair hu)) := by
  let l := subcomplexMap (show carried X (V : Set X) <=
    Max.max (carried X (V : Set X)) (carried X (U : Set X)) from le_sup_left)
  let r := subcomplexMap (show carried X (U : Set X) <=
    Max.max (carried X (V : Set X)) (carried X (U : Set X)) from le_sup_right)
  have po : IsPushout (carriedIncl (show Min.min V U <= V from inf_le_left))
      (carriedIncl (show Min.min V U <= U from inf_le_right)) l r :=
    chainSquare_pushout X (V : Set X) (U : Set X)
  have left : CategoryStruct.comp l (smallIn (sup_le hv hu)) =
      CategoryStruct.comp (back V) (chainIncl hv) := by
    rw [<- back_natural]
    unfold smallIn l
    rw [<- Category.assoc, <- Category.assoc]
    unfold joinIncl carriedIncl
    rw [subcomplexMap_comp, subcomplexMap_comp]
  have right : CategoryStruct.comp r (smallIn (sup_le hv hu)) =
      CategoryStruct.comp (back U) (chainIncl hu) := by
    rw [<- back_natural]
    unfold smallIn r
    rw [<- Category.assoc, <- Category.assoc]
    unfold joinIncl carriedIncl
    rw [subcomplexMap_comp, subcomplexMap_comp]
  exact pushout_cut po (back V) (back U) (chainIncl hv) (chainIncl hu)
    (smallIn (sup_le hv hu)) left right (projectChain inf_le_left) (projectChain hu)
    ((relativeChainFunctor Rat).map (cutMap hu hv)) (kill_overlap V U)
    (chain_natural hu hv) (incl_zero hu)

private theorem factor_apply {A B C D : ChainCategory Rat}
    {f : Quiver.Hom A B} {g : Quiver.Hom B D} {h : Quiver.Hom A C} {i : Quiver.Hom C D}
    (comm : CategoryStruct.comp f g = CategoryStruct.comp h i) (n : Nat)
    (x : A.homology n) (y : C.homology n) (e : induced n h x = y) :
    induced n g (induced n f x) = induced n i y := by
  rw [<- e, <- LinearMap.comp_apply, <- induced_comp, comm, induced_comp, LinearMap.comp_apply]

private theorem induced_back (Y : Opens X) (n : Nat)
    (d : Homology Rat ((Opens.toTopCat X).obj Y) n) :
    induced n (back Y) (induced n (toCarried X Y) d) = d := by
  erw [<- LinearMap.comp_apply, <- induced_comp, go_back]
  let T := rationalChains.obj (TopCat.toSSet.obj ((Opens.toTopCat X).obj Y))
  change ((HomologicalComplex.homologyFunctor (ModuleCat Rat) (ComplexShape.down Nat)
    n).map (CategoryStruct.id T)).hom d = d
  rw [CategoryTheory.Functor.map_id]
  rfl

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3500 in
/-- Subdivision suffices for surjectivity on projections of absolute
classes. There is no need to extend a chosen absolute representative
to the neighborhood. -/
theorem project_cut {R U V W : Opens X} (hu : U <= R) (hv : V <= R)
    (cover : W <= Max.max V U) (n : Nat)
    (d : Homology Rat ((Opens.toTopCat X).obj W) n) :
    Exists fun a : RelativeHomology Rat (cutPair V U) n =>
      relativeHomologyMap Rat n (cutMap hu hv) a =
        (relativeHomologyProjection Rat (nestedPair hu) n).hom
          (openHomologyMap n (cover.trans (sup_le hv hu)) d) := by
  let h := sup_le hv hu
  let u := openHomologyMap n cover d
  have qi : QuasiIso (joinIncl V U) :=
    smallChains_quasiIso X _ _ V.isOpen U.isOpen
  refine Exists.elim (induced_onto n (joinIncl V U)
    (induced n (toCarried X (Max.max V U)) u)) fun w hw => ?_
  have eq : induced n (smallIn h) w = openHomologyMap n (cover.trans h) d := by
    unfold smallIn
    erw [induced_comp, LinearMap.comp_apply, hw, induced_comp, LinearMap.comp_apply,
      <- LinearMap.comp_apply (induced n (carriedIncl h)) (induced n (toCarried X _)),
      toCarried_natural n h, LinearMap.comp_apply, induced_back]
    exact (DFunLike.congr_fun (openHomologyMap_comp n cover h) d).symm
  refine Exists.elim (cut_factor hu hv) fun cut hc => ?_
  refine Exists.intro (induced n cut w) ?_
  exact factor_apply hc n w _ eq

theorem cut_period {R U V W : Opens X} (hu : U <= R) (hv : V <= R)
    (cover : W <= Max.max V U) (n : Nat)
    (c : RelativeCohomology Rat (nestedPair hu) n)
    (d : Homology Rat ((Opens.toTopCat X).obj W) n) :
    Exists fun a : RelativeHomology Rat (cutPair V U) n =>
      relativeCohomologyEquivDualHomology Rat (cutPair V U) n
        (relativeCohomologyMap Rat n (cutMap hu hv) c) a =
      relativeCohomologyEquivDualHomology Rat (nestedPair hu) n c
        ((relativeHomologyProjection Rat (nestedPair hu) n).hom
          (openHomologyMap n (cover.trans (sup_le hv hu)) d)) := by
  refine Exists.elim (project_cut hu hv cover n d) fun a ha => Exists.intro a ?_
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap, ha]

local macro "boundary" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "\u03b4")
local macro "endExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2083")

/-- Boundary of an even-degree relative class in the actual complement. -/
def lowerBoundary (P : TopPair.{0}) (p : Nat) (hp : 0 < p) :
    LinearMap (RingHom.id Rat) (RelativeHomology Rat P (2*p))
      (Homology Rat P.snd (2*p-1)) :=
  (boundary (relativeChainShortComplex_shortExact Rat P) (2*p) (2*p-1)
    (by change 2*p-1+1 = 2*p; omega)).hom

theorem lowerBoundary_zero_iff (P : TopPair.{0}) (p : Nat) (hp : 0 < p)
    (a : RelativeHomology Rat P (2*p)) :
    lowerBoundary P p hp a = 0 <->
      Exists fun d => (relativeHomologyProjection Rat P (2*p)).hom d = a := by
  have ex := endExact (relativeChainShortComplex_shortExact Rat P) (2*p) (2*p-1)
    (by change 2*p-1+1 = 2*p; omega)
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex a

/-- On the whole pair, factoring through the boundary is exactly
annihilation of the projections of absolute classes. -/
theorem factors_on_boundary (P : TopPair.{0}) (p : Nat) (hp : 0 < p)
    (c : RelativeCohomology Rat P (2*p))
    (h : forall d, relativeCohomologyEquivDualHomology Rat P (2*p) c
      ((relativeHomologyProjection Rat P (2*p)).hom d) = 0) :
    Exists fun b : Module.Dual Rat (Homology Rat P.snd (2*p-1)) =>
      forall a, relativeCohomologyEquivDualHomology Rat P (2*p) c a =
        b (lowerBoundary P p hp a) := by
  have mem : Membership.mem (LinearMap.range (lowerBoundary P p hp).dualMap)
      (relativeCohomologyEquivDualHomology Rat P (2*p) c) := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro a ha
    refine Exists.elim ((lowerBoundary_zero_iff P p hp a).mp ha) fun d hd => ?_
    rw [<- hd]
    exact h d
  refine Exists.elim mem fun b hb => Exists.intro b ?_
  exact fun a => (DFunLike.congr_fun hb a).symm

variable {T : TopCat.{0}}

/-- Compare the restriction with a functional of the boundary in the
full complement. The correction is fixed for the entire relative group. -/
def correctedOn {R U V : Opens T} (hu : U <= R) (hv : V <= R)
    (p : Nat) (hp : 0 < p) (c : RelativeCohomology Rat (nestedPair hu) (2*p)) : Prop :=
  Exists fun b : Module.Dual Rat (Homology Rat (nestedPair hu).snd (2*p-1)) =>
    forall a : RelativeHomology Rat (cutPair V U) (2*p),
      relativeCohomologyEquivDualHomology Rat (cutPair V U) (2*p)
        (relativeCohomologyMap Rat (2*p) (cutMap hu hv) c) a =
          b (lowerBoundary (nestedPair hu) p hp
            (relativeHomologyMap Rat (2*p) (cutMap hu hv) a))

set_option maxHeartbeats 1200000 in
/-- A single correction on a neighborhood covering the support is
necessary and sufficient for the absolute class to vanish. -/
theorem correctedOn_iff {R U V : Opens T} (hu : U <= R) (hv : V <= R)
    (cover : R <= Max.max V U) (p : Nat) (hp : 0 < p)
    (c : RelativeCohomology Rat (nestedPair hu) (2*p)) :
    correctedOn hu hv p hp c <->
      forall d, relativeCohomologyEquivDualHomology Rat (nestedPair hu) (2*p) c
        ((relativeHomologyProjection Rat (nestedPair hu) (2*p)).hom d) = 0 := by
  let P := nestedPair hu
  constructor
  next =>
    intro h d
    refine Exists.elim h fun b hb => ?_
    refine Exists.elim (project_cut hu hv cover (2*p) d) fun a ha => ?_
    have id : openHomologyMap (2*p) (cover.trans (sup_le hv hu)) = LinearMap.id := by
      unfold openHomologyMap homologyMap
      rw [show homOfLE (cover.trans (sup_le hv hu)) = CategoryStruct.id _ from rfl,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id]
    rw [id] at ha
    have proj : relativeHomologyMap Rat (2*p) (cutMap hu hv) a =
        (relativeHomologyProjection Rat P (2*p)).hom d := ha
    have eq := hb a
    rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap, proj] at eq
    have zero := (lowerBoundary_zero_iff P p hp
      ((relativeHomologyProjection Rat P (2*p)).hom d)).mpr (Exists.intro d rfl)
    exact eq.trans ((congrArg b zero).trans (map_zero b))
  next =>
    intro h
    refine Exists.elim (factors_on_boundary P p hp c h) fun b hb => Exists.intro b ?_
    intro a
    rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap]
    exact hb _

end
end LegendreTensor.Hodge
