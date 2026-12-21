/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import OpenChains

/-!
# Common representatives on intersections of open sets

Use the exact sequence on chains carried by the two pieces. The two
chosen homology classes must agree on the union. If the inclusion of
the union is injective on homology, equality can be tested in the ambient
space instead.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular
open TopologicalSpace
namespace LegendreTensor.Hodge
noncomputable section

local macro "midEx" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2082")

private theorem induced_composite {A B C : ChainCategory Rat} (n : Nat)
    (f : Quiver.Hom A B) (g : Quiver.Hom B C) (z : A.homology n) :
    induced n g (induced n f z) = induced n (CategoryStruct.comp f g) z :=
  (DFunLike.congr_fun (induced_comp n f g) z).symm

private theorem lift_row {A B C D : ChainCategory Rat} (f : Quiver.Hom A B)
    (g : Quiver.Hom A C) (h : Quiver.Hom B D) (k : Quiver.Hom C D)
    (comm : CategoryStruct.comp f h = CategoryStruct.comp g k)
    (ex : (chainRow f g h k comm).ShortExact) (n : Nat)
    (x : B.homology n) (y : C.homology n) (agree : induced n h x = induced n k y) :
    Exists fun z : A.homology n => induced n f z = x /\ induced n g z = y := by
  let i : Quiver.Hom B (biprod B C) := biprod.inl
  let j : Quiver.Hom C (biprod B C) := biprod.inr
  let l : Quiver.Hom (biprod B C) B := biprod.fst
  let r : Quiver.Hom (biprod B C) C := biprod.snd
  let w := induced n i x - induced n j y
  have hw : induced n (biprod.desc h k) w = 0 := by
    have hi : CategoryStruct.comp i (biprod.desc h k) = h := biprod.inl_desc _ _
    have hj : CategoryStruct.comp j (biprod.desc h k) = k := biprod.inr_desc _ _
    unfold w
    rw [map_sub, induced_composite, hi, induced_composite, hj, agree, sub_self]
  have exactness := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (midEx ex n)
  refine Exists.elim ((exactness w).mp hw) (fun z hz => ?_)
  change induced n (biprod.lift f (-g)) z = w at hz
  refine Exists.intro z (And.intro ?_ ?_)
  next =>
    have H := congrArg (induced n l) hz
    have lf : CategoryStruct.comp (biprod.lift f (-g)) l = f := biprod.lift_fst _ _
    have il : CategoryStruct.comp i l = CategoryStruct.id B := biprod.inl_fst
    have jl : CategoryStruct.comp j l = 0 := biprod.inr_fst
    unfold w at H
    erw [induced_composite, lf, map_sub, induced_composite, il, induced_composite, jl] at H
    simpa [induced, HomologicalComplex.homologyMap_neg] using H
  next =>
    have H := congrArg (induced n r) hz
    have rg : CategoryStruct.comp (biprod.lift f (-g)) r = -g := biprod.lift_snd _ _
    have ir : CategoryStruct.comp i r = 0 := biprod.inl_snd
    have jr : CategoryStruct.comp j r = CategoryStruct.id C := biprod.inr_snd
    unfold w at H
    erw [induced_composite, rg, map_sub, induced_composite, ir, induced_composite, jr] at H
    simp [induced, HomologicalComplex.homologyMap_neg] at H
    exact neg_injective H

local macro "legLeft" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Square "f\u2081\u2082")
local macro "legRight" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Square "f\u2081\u2083")
local macro "sideLeft" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Square "f\u2082\u2084")
local macro "sideRight" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Square "f\u2083\u2084")

private theorem induced_injective {A B : ChainCategory Rat} (n : Nat) (f : Quiver.Hom A B)
    [QuasiIso f] : Function.Injective (induced n f) := by
  have iso := (quasiIsoAt_iff_isIso_homologyMap f n).mp (by infer_instance)
  exact (ModuleCat.mono_iff_injective _).mp (by infer_instance)

variable {X : TopCat.{0}}

/-- Two chosen classes agreeing on the union lift to a single class
on the intersection, in every degree including zero. -/
theorem common_open_lift (n : Nat) (U V : Opens X)
    (x : Homology Rat ((Opens.toTopCat X).obj U) n)
    (y : Homology Rat ((Opens.toTopCat X).obj V) n)
    (agree : openHomologyMap n (show U <= Max.max U V from le_sup_left) x =
      openHomologyMap n (show V <= Max.max U V from le_sup_right) y) :
    Exists fun z : Homology Rat ((Opens.toTopCat X).obj (Min.min U V)) n =>
      openHomologyMap n (show Min.min U V <= U from inf_le_left) z = x /\
      openHomologyMap n (show Min.min U V <= V from inf_le_right) z = y := by
  let W := Max.max U V
  let D := Min.min U V
  let s := (U : Set X)
  let t := (V : Set X)
  let q := smallSquare X s t
  let i := subcomplexMap (sup_le (carried_mono (X := X) (s := s)
    (t := Max.max s t) le_sup_left) (carried_mono (s := t) le_sup_right))
  have qi : QuasiIso i := smallChains_quasiIso X s t U.isOpen V.isOpen
  have e : induced n (sideLeft q) (induced n (toCarried X U) x) =
      induced n (sideRight q) (induced n (toCarried X V) y) := by
    apply induced_injective n i
    have l : CategoryStruct.comp (sideLeft q) i =
        subcomplexMap (carried_mono (X := X) (s := s) (t := (W : Set X)) le_sup_left) :=
      subcomplexMap_comp le_sup_left (sup_le (carried_mono le_sup_left)
        (carried_mono le_sup_right))
    have r : CategoryStruct.comp (sideRight q) i =
        subcomplexMap (carried_mono (X := X) (s := t) (t := (W : Set X)) le_sup_right) :=
      subcomplexMap_comp le_sup_right (sup_le (carried_mono le_sup_left)
        (carried_mono le_sup_right))
    erw [induced_composite n (sideLeft q) i, l, induced_composite n (sideRight q) i, r]
    have a := DFunLike.congr_fun (toCarried_natural n (show U <= W from le_sup_left)) x
    have b := DFunLike.congr_fun (toCarried_natural n (show V <= W from le_sup_right)) y
    exact a.trans ((congrArg (induced n (toCarried X W)) agree).trans b.symm)
  have isoD := toCarried_iso X D
  have isoU := toCarried_iso X U
  have isoV := toCarried_iso X V
  refine Exists.elim (lift_row (legLeft q) (legRight q) (sideLeft q)
    (sideRight q) q.fac (smallRow_shortExact X s t) n _ _ e) (fun w hw => ?_)
  refine Exists.elim (induced_onto n (toCarried X D) w) (fun z hz => ?_)
  refine Exists.intro z (And.intro ?_ ?_)
  next =>
    apply induced_injective n (toCarried X U)
    have a := DFunLike.congr_fun (toCarried_natural n (show D <= U from inf_le_left)) z
    exact a.symm.trans ((congrArg (induced n (legLeft q)) hz).trans hw.1)
  next =>
    apply induced_injective n (toCarried X V)
    have a := DFunLike.congr_fun (toCarried_natural n (show D <= V from inf_le_right)) z
    exact a.symm.trans ((congrArg (induced n (legRight q)) hz).trans hw.2)

/-- Realizability by a class from an open subset of the ambient space. -/
def representedIn (n : Nat) (U W : Opens X) (b : Homology Rat ((Opens.toTopCat X).obj W) n) :
    Prop :=
  Exists fun h : U <= W => Exists fun x => openHomologyMap n h x = b

theorem representedIn_inf (n : Nat) {U V W : Opens X}
    {b : Homology Rat ((Opens.toTopCat X).obj W) n}
    (left : representedIn n U W b) (right : representedIn n V W b)
    (inj : forall h : Max.max U V <= W, Function.Injective (openHomologyMap n h)) :
    representedIn n (Min.min U V) W b := by
  refine Exists.elim left (fun hu hx => Exists.elim right (fun hv hy => ?_))
  refine Exists.elim hx (fun x hxb => Exists.elim hy (fun y hyb => ?_))
  have hu' : U <= Max.max U V := le_sup_left
  have hv' : V <= Max.max U V := le_sup_right
  have hw : Max.max U V <= W := sup_le hu hv
  have agree : openHomologyMap n hu' x = openHomologyMap n hv' y := by
    apply inj hw
    rw [<- LinearMap.comp_apply, <- openHomologyMap_comp, <- LinearMap.comp_apply,
      <- openHomologyMap_comp, hxb, hyb]
  refine Exists.elim (common_open_lift n U V x y agree) (fun z hz => ?_)
  refine Exists.intro ((show Min.min U V <= U from inf_le_left).trans hu)
    (Exists.intro z ?_)
  rw [openHomologyMap_comp n (show Min.min U V <= U from inf_le_left) hu,
    LinearMap.comp_apply, hz.1, hxb]

local macro "startEx" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2081")

local macro "conn" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "\u03b4")

theorem injective_of_relative_vanishing (P : TopPair.{0}) (n : Nat)
    (van : Subsingleton (RelativeHomology Rat P (n + 1))) :
    Function.Injective (homologyMap Rat n P.hom) := by
  have ex := startEx (relativeChainShortComplex_shortExact Rat P) (n+1) n rfl
  have eq := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex
  intro x y h
  have zero : homologyMap Rat n P.hom (x - y) = 0 := by rw [map_sub, h, sub_self]
  refine Exists.elim ((eq (x - y)).mp zero) (fun z hz => ?_)
  change (conn (relativeChainShortComplex_shortExact Rat P) (n+1) n rfl).hom z = x - y at hz
  erw [van.elim z 0, map_zero] at hz
  exact sub_eq_zero.mp hz.symm

local macro "lastEx" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2083")

private theorem row_cancel {A B C D : ChainCategory Rat} (f : Quiver.Hom A B)
    (g : Quiver.Hom A C) (h : Quiver.Hom B D) (k : Quiver.Hom C D)
    (comm : CategoryStruct.comp f h = CategoryStruct.comp g k)
    (ex : (chainRow f g h k comm).ShortExact) (n : Nat)
    (onto : Function.Surjective (induced (n+1) h))
    (z : A.homology n) (left : induced n f z = 0) (right : induced n g z = 0) : z = 0 := by
  have zero : induced n (biprod.lift f (-g)) z = 0 := by
    rw [biprod.lift_eq]
    unfold induced
    rw [HomologicalComplex.homologyMap_add, ModuleCat.hom_add, LinearMap.add_apply]
    change induced n (CategoryStruct.comp f biprod.inl) z +
      induced n (CategoryStruct.comp (-g) biprod.inr) z = 0
    have neg : induced n (-g) z = 0 := by
      unfold induced at right
      simp [induced, HomologicalComplex.homologyMap_neg, right]
    rw [<- induced_composite, <- induced_composite, left, neg, map_zero, map_zero, zero_add]
  have e := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (startEx ex (n+1) n rfl)
  refine Exists.elim ((e z).mp zero) (fun w hw => ?_)
  have e' := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (lastEx ex (n+1) n rfl)
  refine Exists.elim (onto w) (fun x hx => ?_)
  let i : Quiver.Hom B (biprod B C) := biprod.inl
  have mem : Exists fun v => induced (n+1) (biprod.desc h k) v = w := by
    refine Exists.intro (induced (n+1) i x) ?_
    have hi : CategoryStruct.comp i (biprod.desc h k) = h := biprod.inl_desc _ _
    rw [induced_composite, hi]
    exact hx
  exact hw.symm.trans ((e' w).mpr mem)

/-- Lifting the union from one piece one degree higher kills the
connecting homomorphism. The two restriction images then detect a class. -/
theorem detect_intersection (n : Nat) (U V : Opens X)
    (onto : Function.Surjective
      (openHomologyMap (n+1) (show U <= Max.max U V from le_sup_left)))
    (z : Homology Rat ((Opens.toTopCat X).obj (Min.min U V)) n)
    (left : openHomologyMap n (show Min.min U V <= U from inf_le_left) z = 0)
    (right : openHomologyMap n (show Min.min U V <= V from inf_le_right) z = 0) : z = 0 := by
  let W := Max.max U V
  let D := Min.min U V
  let s := (U : Set X)
  let t := (V : Set X)
  let q := smallSquare X s t
  let i := subcomplexMap (sup_le (carried_mono (X := X) (s := s)
    (t := Max.max s t) le_sup_left) (carried_mono (s := t) le_sup_right))
  have qi : QuasiIso i := smallChains_quasiIso X s t U.isOpen V.isOpen
  have isoW := toCarried_iso X W
  have isoD := toCarried_iso X D
  have sur : Function.Surjective (induced (n+1) (sideLeft q)) := by
    intro w
    refine Exists.elim (induced_onto (n+1) (toCarried X W) (induced (n+1) i w))
      (fun y hy => Exists.elim (onto y) (fun x hx => ?_))
    refine Exists.intro (induced (n+1) (toCarried X U) x) ?_
    apply induced_injective (n+1) i
    have l : CategoryStruct.comp (sideLeft q) i =
        subcomplexMap (carried_mono (X := X) (s := s) (t := (W : Set X)) le_sup_left) :=
      subcomplexMap_comp le_sup_left (sup_le (carried_mono le_sup_left)
        (carried_mono le_sup_right))
    erw [induced_composite (n+1) (sideLeft q) i, l]
    have a := DFunLike.congr_fun (toCarried_natural (n+1) (show U <= W from le_sup_left)) x
    exact a.trans ((congrArg (induced (n+1) (toCarried X W)) hx).trans hy)
  apply induced_injective n (toCarried X D)
  refine Eq.trans ?_ (map_zero (induced n (toCarried X D))).symm
  refine row_cancel (legLeft q) (legRight q) (sideLeft q) (sideRight q) q.fac
    (smallRow_shortExact X s t) n sur (induced n (toCarried X D) z) ?_ ?_
  next =>
    have a := DFunLike.congr_fun (toCarried_natural n (show D <= U from inf_le_left)) z
    exact a.trans ((congrArg (induced n (toCarried X U)) left).trans (map_zero _))
  next =>
    have a := DFunLike.congr_fun (toCarried_natural n (show D <= V from inf_le_right)) z
    exact a.trans ((congrArg (induced n (toCarried X V)) right).trans (map_zero _))

/-- The inclusion into the top open is onto below k. Injectivity
is required one degree further down. -/
def homologyRange (k : Nat) (U : Opens X) : Prop :=
  (forall n, n < k -> Function.Surjective
    (openHomologyMap n (show U <= Top.top from le_top))) /\
  forall n, n + 1 < k -> Function.Injective
    (openHomologyMap n (show U <= Top.top from le_top))

theorem homologyRange_of_relative (k : Nat) (U : Opens X)
    (van : forall n, n < k -> Subsingleton (RelativeHomology Rat
      (openInclusionPair X (homOfLE (show U <= Top.top from le_top))) n)) :
    homologyRange k U := by
  constructor
  next =>
    intro n hn b
    let P := openInclusionPair X (homOfLE (show U <= Top.top from le_top))
    apply (relativeProjection_eq_zero_iff P n b).mp
    exact (van n hn).elim _ _
  next =>
    intro n hn
    exact injective_of_relative_vanishing
      (openInclusionPair X (homOfLE (show U <= Top.top from le_top))) n (van _ hn)

/-- The two ranges pass to the intersection when the union is
injective in every degree below k. -/
theorem homologyRange_inf {k : Nat} {U V : Opens X}
    (hu : homologyRange k U) (hv : homologyRange k V)
    (inj : forall n, n < k -> Function.Injective
      (openHomologyMap n (show Max.max U V <= Top.top from le_top))) :
    homologyRange k (Min.min U V) := by
  constructor
  next =>
    intro n hn b
    have u : representedIn n U Top.top b := Exists.intro le_top (hu.1 n hn b)
    have v : representedIn n V Top.top b := Exists.intro le_top (hv.1 n hn b)
    exact (representedIn_inf n u v (fun _ => inj n hn)).choose_spec
  next =>
    intro n hn x y hxy
    have sur : Function.Surjective (openHomologyMap (n+1)
        (show U <= Max.max U V from le_sup_left)) := by
      intro w
      have uw : U <= Max.max U V := le_sup_left
      have wt : Max.max U V <= Top.top := le_top
      refine Exists.elim (hu.1 (n+1) hn (openHomologyMap (n+1) wt w)) (fun a ha => ?_)
      refine Exists.intro a ((inj (n+1) hn) ?_)
      exact (DFunLike.congr_fun (openHomologyMap_comp (n+1) uw wt) a).symm.trans ha
    apply sub_eq_zero.mp
    apply detect_intersection n U V sur
    next =>
      apply hu.2 n hn
      rw [map_zero, <- LinearMap.comp_apply, <- openHomologyMap_comp, map_sub, hxy, sub_self]
    next =>
      apply hv.2 n hn
      rw [map_zero, <- LinearMap.comp_apply, <- openHomologyMap_comp, map_sub, hxy, sub_self]

/-- A closed-set induction with a stricter condition on the overlap.
When adjoining an irreducible closed set, first discard it if its generic
point is already covered. Otherwise all points on the overlap are proper
specializations of that point. -/
theorem support_induction {Y : Type} [TopologicalSpace Y] [NoetherianSpace Y] [QuasiSober Y]
    (depth : Nat -> Y -> Prop)
    (step : forall n x y, depth n x -> Membership.mem (closure ({x} : Set Y)) y ->
      Not (y = x) -> depth (n+1) y)
    (P : Closeds Y -> Nat -> Prop)
    (empty : forall n, P Bot.bot n)
    (point : forall (Z : Closeds Y) (x : Y) (n : Nat), IsGenericPoint x (Z : Set Y) ->
      depth n x -> P Z n)
    (join : forall A B n, P A n -> P B n -> P (Min.min A B) (n+1) -> P (Max.max A B) n)
    (Z : Closeds Y) : forall n, (forall y, Membership.mem (Z : Set Y) y -> depth n y) ->
      P Z n := by
  classical
  apply wellFounded_lt.induction Z
  clear Z
  intro T ih n ht
  refine Exists.elim (NoetherianSpace.exists_finset_irreducible T) (fun S hS => ?_)
  have build (s : Finset (Closeds Y)) (le : s.sup id <= T)
      (irr : forall A, Membership.mem s A -> IsIrreducible (A : Set Y)) : P (s.sup id) n := by
    induction s using Finset.induction_on with
    | empty => simpa using empty n
    | @insert A s ha ind =>
      rw [Finset.sup_insert, id_eq] at le
      rw [Finset.sup_insert, id_eq]
      let B : Closeds Y := s.sup id
      have al : A <= T := (le_sup_left : A <= Max.max A B).trans le
      have bl : B <= T := (le_sup_right : B <= Max.max A B).trans le
      have pb : P B n := ind bl (fun a h => irr a (Finset.mem_insert_of_mem h))
      have ir := irr A (Finset.mem_insert_self _ _)
      let x := ir.genericPoint
      have hx : IsGenericPoint x (A : Set Y) := ir.isGenericPoint_genericPoint A.isClosed
      by_cases mem : Membership.mem (B : Set Y) x
      next =>
        have ab : A <= B := (hx.mem_closed_set_iff B.isClosed).mp mem
        rw [sup_eq_right.mpr ab]
        exact pb
      next =>
        have dx := ht x (al hx.mem)
        refine join A B n (point A x n hx dx) pb ?_
        have lt : Min.min A B < T := by
          apply lt_of_le_not_ge (inf_le_left.trans al)
          intro h
          exact mem ((h (al hx.mem)).2)
        apply ih _ lt
        intro y hy
        apply step n x y dx
        next => rw [hx.def]; exact hy.1
        next =>
          intro e
          exact mem (Eq.mp (congrArg (fun z => Membership.mem (B : Set Y) z) e) hy.2)
  have r := build S hS.2.ge (fun a ha => hS.1 (Subtype.mk a ha))
  rw [hS.2]
  exact r

private theorem openMap_self (n : Nat) (U : Opens X) :
    openHomologyMap n (show U <= U from le_rfl) = LinearMap.id := by
  unfold openHomologyMap homologyMap
  rw [show homOfLE (show U <= U from le_rfl) = CategoryStruct.id _ from rfl,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id]

theorem representedIn_self (n : Nat) (U : Opens X)
    (b : Homology Rat ((Opens.toTopCat X).obj U) n) : representedIn n U U b :=
  Exists.intro le_rfl (Exists.intro b (DFunLike.congr_fun (openMap_self n U) b))

theorem homologyRange_top (k : Nat) :
    homologyRange k (Top.top : Opens X) := by
  constructor
  next => intro n _; rw [openMap_self]; exact Function.surjective_id
  next => intro n _; rw [openMap_self]; exact Function.injective_id

/-- Propagate both the low-degree range and a chosen boundary-degree
class through arbitrary closed supports. The point case only needs to be
supplied on irreducible closed sets. -/
theorem simultaneous_lift {Y : Type} [TopologicalSpace Y] [NoetherianSpace Y] [QuasiSober Y]
    (depth : Nat -> Y -> Prop)
    (step : forall n x y, depth n x -> Membership.mem (closure ({x} : Set Y)) y ->
      Not (y = x) -> depth (n+1) y)
    (off : Closeds Y -> Opens X)
    (bot : off Bot.bot = Top.top)
    (un : forall A B, off (Max.max A B) = Min.min (off A) (off B))
    (inter : forall A B, off (Min.min A B) = Max.max (off A) (off B))
    (p : Nat) (b : Homology Rat ((Opens.toTopCat X).obj Top.top) (2*p))
    (point : forall (Z : Closeds Y) (x : Y) (q : Nat), IsGenericPoint x (Z : Set Y) ->
      depth q x -> homologyRange (2*q) (off Z) /\
      (p <= q -> representedIn (2*p) (off Z) Top.top b))
    (Z : Closeds Y) (hz : forall y, Membership.mem (Z : Set Y) y -> depth p y) :
    representedIn (2*p) (off Z) Top.top b := by
  let P := fun A q => homologyRange (2*q) (off A) /\
    (p <= q -> representedIn (2*p) (off A) Top.top b)
  have empty : forall q, P Bot.bot q := by
    intro q
    unfold P
    rw [bot]
    exact And.intro (homologyRange_top _) (fun _ => representedIn_self _ _ _)
  have join (A B : Closeds Y) (q : Nat) (ha : P A q) (hb : P B q)
      (hab : P (Min.min A B) (q+1)) : P (Max.max A B) q := by
    have hinj := hab.1.2
    rw [inter] at hinj
    unfold P
    rw [un]
    refine And.intro (homologyRange_inf ha.1 hb.1 (fun n hn => hinj n (by omega))) ?_
    intro hp
    exact representedIn_inf _ (ha.2 hp) (hb.2 hp) (fun _ => hinj (2*p) (by omega))
  exact (support_induction depth step P empty point join Z p hz).2 le_rfl

end
end LegendreTensor.Hodge
