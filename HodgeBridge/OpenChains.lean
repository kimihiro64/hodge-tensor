/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CompactImage
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Excision.Field
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.SubsetChains
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.Square
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Finite Betti numbers and global period observers

For two open sets the small-chain complex is a pushout over their
intersection. Subdivision compares it to all chains on the union.
Naturality of the connecting map lets us use finite images between
different opens in the compact induction of CompactImage.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular
open TopologicalSpace
namespace LegendreTensor.Hodge
noncomputable section

variable {X : TopCat.{0}}

/-- Singular simplices of X carried by a subset. -/
def carried (X : TopCat.{0}) (s : Set X) : (TopCat.toSSet.obj X).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map (topologicalSubsetInclusion X s))

theorem carried_mono {s t : Set X} (h : s <= t) : carried X s <= carried X t := by
  intro n x hx
  exact (singularSimplex_mem_range_subset X t x).mpr
    (((singularSimplex_mem_range_subset X s x).mp hx).trans h)

theorem carried_inf (X : TopCat.{0}) (s t : Set X) :
    Min.min (carried X s) (carried X t) = carried X (Min.min s t) := by
  apply le_antisymm
  next =>
    intro n x hx
    exact (singularSimplex_mem_range_subset X (Min.min s t) x).mpr
      (Set.subset_inter ((singularSimplex_mem_range_subset X s x).mp hx.1)
        ((singularSimplex_mem_range_subset X t x).mp hx.2))
  next => exact le_inf (carried_mono inf_le_left) (carried_mono inf_le_right)

abbrev rationalChains :=
  (SSet.chainComplexFunctor.{0} (ModuleCat.{0} Rat)).obj (ModuleCat.of Rat Rat)

theorem rationalChains_colimits : PreservesColimitsOfShape WalkingSpan rationalChains := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro i
  change PreservesColimitsOfShape WalkingSpan (CategoryTheory.Functor.comp
    ((CategoryTheory.evaluation (Opposite SimplexCategory) (Type 0)).obj
      (Opposite.op (SimplexCategory.mk i)))
    (sigmaConst.obj (ModuleCat.of Rat Rat)))
  infer_instance

theorem rationalChains_monos (A B : SSet.{0}) (f : Quiver.Hom A B) [Mono f] :
    Mono (rationalChains.map f) := by
  dsimp [rationalChains, SSet.chainComplexFunctor]
  apply +allowSynthFailures CategoryTheory.Functor.map_mono

def unionSquare (X : TopCat.{0}) (s t : Set X) : Square SSet.{0} :=
  Square.mk
    (SSet.Subcomplex.homOfLE (carried_mono (X := X) (s := Min.min s t) (t := s) inf_le_left))
    (SSet.Subcomplex.homOfLE (carried_mono (X := X) (s := Min.min s t) (t := t) inf_le_right))
    (SSet.Subcomplex.homOfLE (le_sup_left (a := carried X s) (b := carried X t)))
    (SSet.Subcomplex.homOfLE (le_sup_right (a := carried X s) (b := carried X t))) rfl

theorem unionSquare_pushout (X : TopCat.{0}) (s t : Set X) :
    (unionSquare X s t).IsPushout := by
  let sq : SSet.Subcomplex.BicartSq (carried X (Min.min s t)) (carried X s) (carried X t)
      (Max.max (carried X s) (carried X t)) := Lattice.BicartSq.mk rfl (carried_inf X s t)
  exact sq.isPushout

theorem chainSquare_pushout (X : TopCat.{0}) (s t : Set X) :
    ((unionSquare X s t).map rationalChains).IsPushout :=
  by
    have cols := rationalChains_colimits
    exact (unionSquare_pushout X s t).map rationalChains

section Exact

variable {A B C D : ChainCategory Rat}
    (f : Quiver.Hom A B) (g : Quiver.Hom A C)
    (h : Quiver.Hom B D) (k : Quiver.Hom C D)
    (comm : CategoryStruct.comp f h = CategoryStruct.comp g k)

/-- The difference of the intersection inclusions followed by the
sum of the two inclusions into small chains. -/
def chainRow : ShortComplex (ChainCategory Rat) :=
  ShortComplex.mk (biprod.lift f (-g)) (biprod.desc h k)
    (Square.mk f g h k comm).cokernelCofork.condition

theorem chainRow_shortExact [mf : Mono f] (push : IsPushout f g h k) :
    (chainRow f g h k comm).ShortExact := by
  let S := chainRow f g h k comm
  have mono : Mono S.f := by
    have proj : CategoryStruct.comp S.f biprod.fst = f :=
      biprod.lift_fst f (-g)
    have after : Mono (CategoryStruct.comp S.f biprod.fst) := by
      rw [proj]
      exact mf
    exact mono_of_mono S.f biprod.fst
  have sq : (Square.mk f g h k comm).IsPushout := push
  have both := (S.exact_and_epi_g_iff_g_is_cokernel).mpr
    (Nonempty.intro sq.isColimitCokernelCofork)
  exact @ShortComplex.ShortExact.mk _ _ _ S both.1 mono both.2

/-- Inclusions on all four corners induce a map of the exact rows. -/
def chainRowMap {A' B' C' D' : ChainCategory Rat}
    (f' : Quiver.Hom A' B') (g' : Quiver.Hom A' C')
    (h' : Quiver.Hom B' D') (k' : Quiver.Hom C' D')
    (comm' : CategoryStruct.comp f' h' = CategoryStruct.comp g' k')
    (a : Quiver.Hom A A') (b : Quiver.Hom B B')
    (c : Quiver.Hom C C') (d : Quiver.Hom D D')
    (fa : CategoryStruct.comp a f' = CategoryStruct.comp f b)
    (ga : CategoryStruct.comp a g' = CategoryStruct.comp g c)
    (hb : CategoryStruct.comp b h' = CategoryStruct.comp h d)
    (kc : CategoryStruct.comp c k' = CategoryStruct.comp k d) :
    Quiver.Hom (chainRow f g h k comm) (chainRow f' g' h' k' comm') := by
  refine ShortComplex.homMk a (biprod.map b c) d ?_ ?_
  next =>
    apply biprod.hom_ext
    next => simp [chainRow, fa]
    next => simp [chainRow, ga]
  next =>
    apply biprod.hom_ext'
    next => simp [chainRow, hb]
    next => simp [chainRow, kc]

end Exact

local macro "legLeft" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Square "f\u2081\u2082")
local macro "legRight" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Square "f\u2081\u2083")
local macro "sideLeft" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Square "f\u2082\u2084")
local macro "sideRight" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Square "f\u2083\u2084")

abbrev smallSquare (X : TopCat.{0}) (s t : Set X) :=
  (unionSquare X s t).map rationalChains

def smallRow (X : TopCat.{0}) (s t : Set X) : ShortComplex (ChainCategory Rat) :=
  let sq := smallSquare X s t
  chainRow (legLeft sq) (legRight sq) (sideLeft sq) (sideRight sq) sq.fac

theorem smallRow_shortExact (X : TopCat.{0}) (s t : Set X) :
    (smallRow X s t).ShortExact := by
  let sq := smallSquare X s t
  have mon : Mono (legLeft sq) := by
    refine @rationalChains_monos _ _ (legLeft (unionSquare X s t)) ?_
    exact SSet.Subcomplex.mono_homOfLE
      (carried_mono (X := X) (s := Min.min s t) (t := s) inf_le_left)
  exact chainRow_shortExact (legLeft sq) (legRight sq) (sideLeft sq)
    (sideRight sq) sq.fac (chainSquare_pushout X s t)

/-- Rational chains on an inclusion of subcomplexes. -/
abbrev subcomplexMap {A B : (TopCat.toSSet.obj X).Subcomplex} (h : A <= B) :=
  rationalChains.map (SSet.Subcomplex.homOfLE h)

theorem subcomplexMap_comp {A B C : (TopCat.toSSet.obj X).Subcomplex}
    (h : A <= B) (k : B <= C) :
    CategoryStruct.comp (subcomplexMap h) (subcomplexMap k) = subcomplexMap (h.trans k) := by
  unfold subcomplexMap
  rw [<- CategoryTheory.Functor.map_comp, SSet.Subcomplex.homOfLE_comp]

theorem subcomplexMap_square {A B C D : (TopCat.toSSet.obj X).Subcomplex}
    (h : A <= B) (k : B <= D) (l : A <= C) (m : C <= D) :
    CategoryStruct.comp (subcomplexMap h) (subcomplexMap k) =
    CategoryStruct.comp (subcomplexMap l) (subcomplexMap m) := by
  rw [subcomplexMap_comp, subcomplexMap_comp]

/-- Enlarge both pieces, including their intersection. -/
def smallRowMap {s t u v : Set X} (h : s <= u) (k : t <= v) :
    Quiver.Hom (smallRow X s t) (smallRow X u v) := by
  let left := carried_mono h
  let right := carried_mono k
  let sq := smallSquare X s t
  let sq' := smallSquare X u v
  exact chainRowMap (legLeft sq) (legRight sq) (sideLeft sq) (sideRight sq) sq.fac
    (legLeft sq') (legRight sq') (sideLeft sq') (sideRight sq') sq'.fac
    (subcomplexMap (carried_mono (inf_le_inf h k)))
    (subcomplexMap left) (subcomplexMap right) (subcomplexMap (sup_le_sup left right))
    (subcomplexMap_square (carried_mono (inf_le_inf h k))
      (carried_mono inf_le_left) (carried_mono inf_le_left) left)
    (subcomplexMap_square (carried_mono (inf_le_inf h k))
      (carried_mono inf_le_right) (carried_mono inf_le_right) right)
    (subcomplexMap_square left le_sup_left le_sup_left (sup_le_sup left right))
    (subcomplexMap_square right le_sup_right le_sup_right (sup_le_sup left right))

local macro "boundary" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "\u03b4")
local macro "boundaryNatural" : term =>
  return Lean.mkIdent (Lean.Name.str `HomologicalComplex.HomologySequence "\u03b4_naturality")

/-- Naturality at consecutive degrees for the actual small-chain rows. -/
theorem smallRow_boundary_natural {s t u v : Set X} (h : s <= u) (k : t <= v) (n : Nat) :
    CategoryStruct.comp (boundary (smallRow_shortExact X s t) (n+1) n rfl)
      (HomologicalComplex.homologyMap (subcomplexMap (carried_mono (inf_le_inf h k))) n) =
    CategoryStruct.comp (HomologicalComplex.homologyMap
      (subcomplexMap (sup_le_sup (carried_mono h) (carried_mono k))) (n+1))
      (boundary (smallRow_shortExact X u v) (n+1) n rfl) :=
  boundaryNatural (smallRowMap h k) (smallRow_shortExact X s t) (smallRow_shortExact X u v)
    (n+1) n rfl

/-- The map of simplicial sets for the inclusion of a subset. -/
abbrev intoAmbient (X : TopCat.{0}) (s : Set X) :=
  TopCat.toSSet.map (topologicalSubsetInclusion X s)

theorem intoAmbient_mono (X : TopCat.{0}) (s : Set X) : Mono (intoAmbient X s) := by
  have mono : Mono (topologicalSubsetInclusion X s) :=
    (TopCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
  exact TopCat.toSSet.map_mono _

/-- The two subsets viewed in their union. -/
def twoPieces (X : TopCat.{0}) (s t : Set X) :
    Bool -> Set (TopCat.of (Max.max s t : Set X)) :=
  fun i => if i then {x | Membership.mem s x.val} else {x | Membership.mem t x.val}

theorem twoPieces_cover (X : TopCat.{0}) (s t : Set X) :
    Set.iUnion (twoPieces X s t) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  apply Set.mem_iUnion.mpr
  have mem : Membership.mem s x.val \/ Membership.mem t x.val := x.property
  cases mem with
  | inl left => exact Exists.intro true left
  | inr right => exact Exists.intro false right

local macro "subIn" : term =>
  return Lean.mkIdent (Lean.Name.str `SSet.Subcomplex "\u03b9")

/-- The simplices small for the two-open cover have exactly the
required images inside the ambient simplicial set. -/
theorem twoPieces_range (X : TopCat.{0}) (s t : Set X) :
    SSet.Subcomplex.range (CategoryStruct.comp
      (subIn (coverSmallSingularSubcomplex (TopCat.of (Max.max s t : Set X)) (twoPieces X s t)))
      (intoAmbient X (Max.max s t))) = Max.max (carried X s) (carried X t) := by
  let Y := TopCat.of (Max.max s t : Set X)
  let j := intoAmbient X (Max.max s t)
  have equiv (n : Opposite SimplexCategory) (y : (TopCat.toSSet.obj Y).obj n) :
      Membership.mem (coverSmallSingularSubcomplex Y (twoPieces X s t) |>.obj n) y <->
        Membership.mem ((Max.max (carried X s) (carried X t)).obj n) (j.app n y) := by
    rw [mem_coverSmallSingularSubcomplex_iff]
    change (Exists fun i => Membership.mem (carried Y (twoPieces X s t i) |>.obj n) y) <->
      (Membership.mem ((carried X s).obj n) (j.app n y) \/
       Membership.mem ((carried X t).obj n) (j.app n y))
    unfold carried
    simp only [singularSimplex_mem_range_subset, Set.range_subset_iff]
    constructor
    next =>
      intro ex
      refine Exists.elim ex (fun i hi => ?_)
      cases i with
      | false => exact Or.inr hi
      | true => exact Or.inl hi
    next =>
      intro ex
      cases ex with
      | inl hs => exact Exists.intro true hs
      | inr ht => exact Exists.intro false ht
  apply le_antisymm
  next =>
    intro n x hx
    refine Exists.elim hx (fun y hy => ?_)
    subst x
    exact (equiv n y.val).mp y.property
  next =>
    intro n x hx
    have sub : Max.max (carried X s) (carried X t) <= carried X (Max.max s t) :=
      sup_le (carried_mono le_sup_left) (carried_mono le_sup_right)
    refine Exists.elim (sub _ hx) (fun y hy => ?_)
    subst x
    exact Exists.intro (Subtype.mk y ((equiv n y).mpr hx)) rfl

theorem range_quasiIso {R S T : SSet.{0}} (p : Quiver.Hom R S) (i : Quiver.Hom S T)
    [Mono p] [Mono i] (small : QuasiIso (rationalChains.map p))
    (A B : T.Subcomplex) (h : A <= B)
    (ha : SSet.Subcomplex.range (CategoryStruct.comp p i) = A)
    (hb : SSet.Subcomplex.range i = B) :
    QuasiIso (rationalChains.map (SSet.Subcomplex.homOfLE h)) := by
  subst A B
  let a := SSet.Subcomplex.toRange (CategoryStruct.comp p i)
  let b := SSet.Subcomplex.toRange i
  have eq : CategoryStruct.comp a (SSet.Subcomplex.homOfLE h) = CategoryStruct.comp p b := by
    apply (cancel_mono (subIn (SSet.Subcomplex.range i))).mp
    rfl
  apply (quasiIso_iff_comp_left (rationalChains.map a) _).mp
  rw [<- CategoryTheory.Functor.map_comp, eq, CategoryTheory.Functor.map_comp]
  infer_instance

theorem smallChains_quasiIso (X : TopCat.{0}) (s t : Set X) (hs : IsOpen s) (ht : IsOpen t) :
    QuasiIso (subcomplexMap (sup_le (carried_mono (X := X) (s := s)
      (t := Max.max s t) le_sup_left) (carried_mono (s := t) le_sup_right))) := by
  let Y := TopCat.of (Max.max s t : Set X)
  let U := twoPieces X s t
  have op (i : Bool) : IsOpen (U i) := by
    cases i with
    | false => exact ht.preimage continuous_subtype_val
    | true => exact hs.preimage continuous_subtype_val
  have mon := intoAmbient_mono X (Max.max s t)
  refine range_quasiIso (subIn (coverSmallSingularSubcomplex Y U))
    (intoAmbient X (Max.max s t)) ?_ _ _ _ (twoPieces_range X s t) rfl
  change QuasiIso (coverSmallRationalSingularChainInclusion Y U)
  rw [<- coverSmallRationalChainHomotopyEquiv_of_openCover_hom Y U op (twoPieces_cover X s t)]
  infer_instance

section Finite

variable {D E F G M : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    [AddCommGroup G] [AddCommGroup M] [Module Rat D] [Module Rat E] [Module Rat F]
    [Module Rat G] [Module Rat M]

/-- The dimension can be infinite on both sides. Only the image
of the particular rational homology map is at issue. -/
def smallImage (f : LinearMap (RingHom.id Rat) D E) : Prop :=
  FiniteDimensional Rat (LinearMap.range f)

theorem smallImage.pre {f : LinearMap (RingHom.id Rat) D E} (hf : smallImage f)
    (g : LinearMap (RingHom.id Rat) F D) : smallImage (f.comp g) :=
  @Submodule.finiteDimensional_of_le Rat E _ _ _ _ _ hf (LinearMap.range_comp_le_range g f)

theorem smallImage.post {f : LinearMap (RingHom.id Rat) D E} (hf : smallImage f)
    (g : LinearMap (RingHom.id Rat) E F) : smallImage (g.comp f) := by
  unfold smallImage at *
  rw [LinearMap.range_comp]
  exact Module.Finite.map _ _

theorem smallImage.cancel {f : LinearMap (RingHom.id Rat) D E}
    {g : LinearMap (RingHom.id Rat) E F} (h : smallImage (g.comp f))
    (onto : Function.Surjective f) : smallImage g := by
  unfold smallImage at *
  rwa [LinearMap.range_comp_of_range_eq_top g (LinearMap.range_eq_top.mpr onto)] at h

/-- Only the boundary image and the image from the two larger pieces
need to be finite. Lift the first one and subtract it before applying
exactness to the remaining vectors. -/
theorem smallImage_exact (a : LinearMap (RingHom.id Rat) D E)
    (b : LinearMap (RingHom.id Rat) F E) (d : LinearMap (RingHom.id Rat) E G)
    (p : LinearMap (RingHom.id Rat) E M)
    (ex : forall x, d x = 0 -> Exists fun y => b y = x)
    (ha : smallImage (d.comp a)) (hb : smallImage (p.comp b)) :
    smallImage (p.comp a) := by
  let r := (d.comp a).rangeRestrict
  have onto : Function.Surjective r := by
    intro x
    exact Exists.elim x.property (fun z hz => Exists.intro z (Subtype.ext hz))
  refine Exists.elim (r.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)) (fun l hl => ?_)
  let q := (p.comp a).comp l
  have dim : FiniteDimensional Rat (LinearMap.range (d.comp a)) := ha
  have first := LinearMap.finiteDimensional_range q
  have second : FiniteDimensional Rat (LinearMap.range (p.comp b)) := hb
  have both := Submodule.finiteDimensional_sup (LinearMap.range q) (LinearMap.range (p.comp b))
  refine @Submodule.finiteDimensional_of_le Rat M _ _ _ _ _ both ?_
  intro y hy
  refine Exists.elim hy (fun x hx => ?_)
  subst y
  have z : d (a x - a (l (r x))) = 0 := by
    have eq : r (l (r x)) = r x := DFunLike.congr_fun hl (r x)
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val eq.symm
  refine Exists.elim (ex _ z) (fun t ht => ?_)
  apply Submodule.mem_sup.mpr
  refine Exists.intro (q (r x)) (And.intro (Exists.intro _ rfl) ?_)
  refine Exists.intro ((p.comp b) t) (And.intro (Exists.intro _ rfl) ?_)
  change p (a (l (r x))) + p (b t) = p (a x)
  rw [ht, map_sub, add_sub_cancel]

end Finite

/-- Homology map in the category of rational chains. -/
abbrev induced {A B : ChainCategory Rat} (n : Nat) (f : Quiver.Hom A B) :=
  (HomologicalComplex.homologyMap f n).hom

theorem induced_comp {A B C : ChainCategory Rat} (n : Nat) (f : Quiver.Hom A B)
    (g : Quiver.Hom B C) :
    induced n (CategoryStruct.comp f g) = (induced n g).comp (induced n f) := by
  unfold induced
  rw [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]

theorem induced_onto {A B : ChainCategory Rat} (n : Nat) (f : Quiver.Hom A B) [QuasiIso f] :
    Function.Surjective (induced n f) := by
  have iso := (quasiIsoAt_iff_isIso_homologyMap f n).mp (by infer_instance)
  exact (ModuleCat.epi_iff_surjective _).mp (by infer_instance)

theorem induced_desc {A B C : ChainCategory Rat} (n : Nat)
    (f : Quiver.Hom A C) (g : Quiver.Hom B C)
    (hf : smallImage (induced n f)) (hg : smallImage (induced n g)) :
    smallImage (induced n (biprod.desc f g)) := by
  rw [biprod.desc_eq]
  unfold induced
  rw [HomologicalComplex.homologyMap_add, ModuleCat.hom_add]
  change smallImage (induced n (CategoryStruct.comp biprod.fst f) +
    induced n (CategoryStruct.comp biprod.snd g))
  rw [induced_comp, induced_comp]
  have fin1 := hf.pre (induced n (biprod.fst (X := A) (Y := B)))
  have fin2 := hg.pre (induced n (biprod.snd (X := A) (Y := B)))
  unfold smallImage at *
  exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le _ _)

/-- Reduce finite image on the union to the two pieces after descent. -/
theorem induced_desc_post {A B C D : ChainCategory Rat} (n : Nat)
    (f : Quiver.Hom A C) (g : Quiver.Hom B C) (p : Quiver.Hom C D)
    (hf : smallImage (induced n (CategoryStruct.comp f p)))
    (hg : smallImage (induced n (CategoryStruct.comp g p))) :
    smallImage ((induced n p).comp (induced n (biprod.desc f g))) := by
  have eq : CategoryStruct.comp (biprod.desc f g) p =
      biprod.desc (CategoryStruct.comp f p) (CategoryStruct.comp g p) := by
    apply biprod.hom_ext' <;> simp
  rw [<- induced_comp, eq]
  exact induced_desc n _ _ hf hg

/-- The singular chains on an open set identify with chains on
the subcomplex of simplices carried by that open set. -/
abbrev toCarried (X : TopCat.{0}) (A : Opens X) :=
  rationalChains.map (SSet.Subcomplex.toRange (intoAmbient X (A : Set X)))

theorem toCarried_iso (X : TopCat.{0}) (A : Opens X) : IsIso (toCarried X A) := by
  have mono := intoAmbient_mono X (A : Set X)
  unfold toCarried
  infer_instance

theorem toCarried_natural (n : Nat) {A B : Opens X} (h : A <= B) :
    (induced n (subcomplexMap (carried_mono (X := X) (s := (A : Set X))
      (t := (B : Set X)) h))).comp (induced n (toCarried X A)) =
    (induced n (toCarried X B)).comp (openHomologyMap n h) := by
  let i := TopCat.toSSet.map ((Opens.toTopCat X).map (homOfLE h))
  let j := SSet.Subcomplex.homOfLE (carried_mono (X := X) (s := (A : Set X))
    (t := (B : Set X)) h)
  let a := SSet.Subcomplex.toRange (intoAmbient X (A : Set X))
  let b := SSet.Subcomplex.toRange (intoAmbient X (B : Set X))
  have eq : CategoryStruct.comp a j = CategoryStruct.comp i b := by
    apply (cancel_mono (subIn (carried X (B : Set X)))).mp
    rfl
  change (induced n (rationalChains.map j)).comp (induced n (rationalChains.map a)) =
    (induced n (rationalChains.map b)).comp (induced n (rationalChains.map i))
  erw [<- induced_comp, <- induced_comp, <- CategoryTheory.Functor.map_comp, eq,
    CategoryTheory.Functor.map_comp]
  rfl

theorem openImage_iff_carried (n : Nat) {A B : Opens X} (h : A <= B) :
    openImage n A B <->
      smallImage (induced n (subcomplexMap (carried_mono (X := X) (s := (A : Set X))
        (t := (B : Set X)) h))) := by
  have ia := toCarried_iso X A
  have ib := toCarried_iso X B
  constructor
  next =>
    intro finite
    have sm : smallImage (openHomologyMap n h) := finite h
    have pair := sm.post (induced n (toCarried X B))
    erw [<- toCarried_natural n h] at pair
    exact pair.cancel (induced_onto n (toCarried X A))
  next =>
    intro finite _
    have pair := finite.pre (induced n (toCarried X A))
    erw [toCarried_natural n h] at pair
    let bi := inv (toCarried X B)
    have ident : CategoryStruct.comp (toCarried X B) bi = CategoryStruct.id _ :=
      IsIso.hom_inv_id _
    have result := pair.post (induced n bi)
    erw [<- LinearMap.comp_assoc, <- induced_comp, ident] at result
    unfold induced at result
    erw [HomologicalComplex.homologyMap_id, ModuleCat.hom_id, LinearMap.id_comp] at result
    exact result

local macro "endExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2083")

/-- Finite images propagate from the two larger pieces and from
the inclusion on intersections in the preceding degree. -/
theorem finite_small_union {s t u v w : Set X} (hs : s <= u) (ht : t <= v)
    (hu : u <= w) (hv : v <= w) (n : Nat)
    (left : smallImage (induced n (subcomplexMap (carried_mono hu))))
    (right : smallImage (induced n (subcomplexMap (carried_mono hv))))
    (lower : forall k, n = k + 1 ->
      smallImage (induced k (subcomplexMap (carried_mono (inf_le_inf hs ht))))) :
    smallImage (induced n (subcomplexMap
      (sup_le (carried_mono (hs.trans hu)) (carried_mono (ht.trans hv))))) := by
  let p := subcomplexMap (sup_le (carried_mono hu) (carried_mono hv))
  let a := subcomplexMap (sup_le_sup (carried_mono hs) (carried_mono ht))
  let row := smallRow X u v
  have exactRow := smallRow_shortExact X u v
  have pieces : smallImage ((induced n p).comp (induced n row.g)) := by
    refine induced_desc_post n (sideLeft (smallSquare X u v)) (sideRight (smallSquare X u v))
      p ?_ ?_
    next =>
      change smallImage (induced n (CategoryStruct.comp
        (subcomplexMap (le_sup_left (a := carried X u) (b := carried X v))) p))
      unfold p
      rw [subcomplexMap_comp]
      exact left
    next =>
      change smallImage (induced n (CategoryStruct.comp
        (subcomplexMap (le_sup_right (a := carried X u) (b := carried X v))) p))
      unfold p
      rw [subcomplexMap_comp]
      exact right
  have eq : subcomplexMap (sup_le (carried_mono (hs.trans hu))
      (carried_mono (ht.trans hv))) = CategoryStruct.comp a p :=
    (subcomplexMap_comp _ _).symm
  rw [eq, induced_comp]
  cases n with
  | zero =>
    have epi : Epi row.g := exactRow.epi_g
    have sur := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel row.g 0 (by simp)
    exact (pieces.cancel ((ModuleCat.epi_iff_surjective _).mp sur)).pre _
  | succ k =>
    let d := boundary exactRow (k+1) k rfl
    have ex := endExact exactRow (k+1) k rfl
    have ker := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex
    refine smallImage_exact (induced (k+1) a) (induced (k+1) row.g) d.hom _ ?_
      ?_ pieces
    next => exact fun x hx => (ker x).mp hx
    next =>
      have nat := congrArg ModuleCat.Hom.hom (smallRow_boundary_natural hs ht k)
      exact Eq.mp (congrArg smallImage nat)
        ((lower k rfl).pre (boundary (smallRow_shortExact X s t) (k+1) k rfl).hom)

/-- The finite image gluing step, for all open subsets. -/
theorem unionImage_all (Y : TopCat.{0}) (n : Nat) : unionImage Y n := by
  intro A B V W U av bw vu wu fv fw lo
  have left := (openImage_iff_carried n vu).mp fv
  have right := (openImage_iff_carried n wu).mp fw
  have sub : (A : Set Y) <= (V : Set Y) := av
  have sub' : (B : Set Y) <= (W : Set Y) := bw
  have through := finite_small_union sub sub' (w := (U : Set Y)) vu wu n left right
    (fun k eq => (openImage_iff_carried k (inf_le_inf av bw)).mp (lo k eq))
  have incl : Max.max A B <= U := sup_le (av.trans vu) (bw.trans wu)
  apply (openImage_iff_carried n incl).mpr
  have q := smallChains_quasiIso Y A B A.isOpen B.isOpen
  let i := subcomplexMap (sup_le (carried_mono (X := Y) (s := (A : Set Y))
      (t := (Max.max A B : Set Y)) le_sup_left) (carried_mono (s := (B : Set Y)) le_sup_right))
  have qi : QuasiIso i := q
  refine smallImage.cancel (f := induced n i) ?_ (induced_onto n i)
  unfold i
  rw [<- induced_comp, subcomplexMap_comp]
  exact through

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

/-- Every rational Betti space used by the period comparisons is finite dimensional. -/
theorem period_homology_finite (X : CycleBase) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (k : Nat) :
    FiniteDimensional Rat (Homology Rat (supportPair X Top.top).fst k) :=
  period_homology_of_unionImage X (unionImage_all _) k

/-- One homology class realizes the separating functional on the Hodge
space and kills every algebraic class, simultaneously for all tests. -/
theorem not_hodge_forces_global_periods (failure : Not HodgeConjecture) :
    Exists fun X : CycleBase =>
    Exists fun integral : IsIntegral X.left =>
    Exists fun smooth : Smooth X.hom =>
    Exists fun projective : IsProjective X.hom =>
    Exists fun p : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      let H := hodgeClasses Rat X p
      let C := sSup {Submodule.span Rat {cycleComponentSheafClass X x hx} |
        (x : X.left) (hx : Order.coheight x = p)}
      forall T : Submodule Rat H, Exists fun u : Module.Dual Rat H =>
        Exists fun h : H => u h = 1 /\ visibleClasses H C <= LinearMap.ker u /\
          (T <= LinearMap.ker u \/ (forall x : T.dualAnnihilator, x.val h = 0)) /\
          (forall (U : Type) [AddCommGroup U] [Module Rat U] (n : Nat), powerTest H u h U n) /\
          Exists fun b => answersPeriods H C (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap
            u h Set.univ b :=
  global_periods_of_unionImage failure (fun _ _ _ _ => unionImage_all _)

end
end LegendreTensor.Hodge
