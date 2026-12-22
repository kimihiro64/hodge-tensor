/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FiniteCarrier
import OverlapBoundary

/-!
# Descend a period while retaining all constraints on its homology lifts
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

local macro "boundaryNatural" : term =>
  return Lean.mkIdent (Lean.Name.str `HomologicalComplex.HomologySequence "\u03b4_naturality")
local macro "cokerProjectionNat" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.coker "\u03c0")
local macro "startEx" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2081")

private def pairRowMap {P Q : TopPair.{0}} (f : Quiver.Hom P Q) :
    Quiver.Hom (relativeChainShortComplex Rat P) (relativeChainShortComplex Rat Q) := by
  let u := (chainPairFunctor Rat).map f
  exact ShortComplex.homMk (Arrow.Hom.left u) (Arrow.Hom.right u)
    ((relativeChainFunctor Rat).map f) (Arrow.w u)
      ((cokerProjectionNat (ChainCategory Rat)).naturality u)

local macro "boundary" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "\u03b4")
local macro "endExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2083")

/-- The connecting map in all positive degrees, including degree one. -/
def downMap (P : TopPair.{0}) (n : Nat) :
    LinearMap (RingHom.id Rat) (RelativeHomology Rat P (n+1)) (Homology Rat P.snd n) :=
  (boundary (relativeChainShortComplex_shortExact Rat P) (n+1) n rfl).hom

theorem downMap_zero (P : TopPair.{0}) (n : Nat) (a : RelativeHomology Rat P (n+1)) :
    downMap P n a = 0 <->
      Exists fun d => (relativeHomologyProjection Rat P (n+1)).hom d = a := by
  have ex := endExact (relativeChainShortComplex_shortExact Rat P) (n+1) n rfl
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex a

theorem downMap_killed (P : TopPair.{0}) (n : Nat) (a : RelativeHomology Rat P (n+1)) :
    homologyMap Rat n P.hom (downMap P n a) = 0 := by
  have ex := startEx (relativeChainShortComplex_shortExact Rat P) (n+1) n rfl
  have eq := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex
  exact (eq _).mpr (Exists.intro a rfl)

theorem downMap_natural {P Q : TopPair.{0}} (f : Quiver.Hom P Q) (n : Nat)
    (a : RelativeHomology Rat P (n+1)) :
    homologyMap Rat n (TopPair.Hom.snd f) (downMap P n a) =
      downMap Q n (relativeHomologyMap Rat (n+1) f a) := by
  have eq := boundaryNatural (pairRowMap f) (relativeChainShortComplex_shortExact Rat P)
    (relativeChainShortComplex_shortExact Rat Q) (n+1) n rfl
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) a

private theorem trivial_successor (Y : TopCat.{0}) [ContractibleSpace Y] (n : Nat) :
    Subsingleton (Homology Rat Y (n+1)) := by
  have ex := singularChainComplex_exactAt_of_contractible Rat Y (n+1) (Nat.succ_ne_zero n)
  have z : IsZero (Homology Rat Y (n+1)) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ex
  exact ModuleCat.isZero_iff_subsingleton.mp z

variable {Y : TopCat.{0}} {R W T : Opens Y} (n : Nat)
  (h : Max.max T W <= R) (K : Submodule Rat (OpenGroup (n+1) R))

private abbrev before (T W : Opens Y) :=
  nestedPair (show W <= Max.max T W from le_sup_right)

private def fromPatch (T W : Opens Y) : Quiver.Hom (cutPair T W) (before T W) :=
  cutMap le_sup_right le_sup_left

private abbrev projectOlder (T W : Opens Y) :
    LinearMap (RingHom.id Rat) (OpenGroup (n+1) (Max.max T W))
      (RelativeHomology Rat (before T W) (n+1)) :=
  (relativeHomologyProjection Rat (before T W) (n+1)).hom

/-- Keep an absolute lift and a relative lift together. The first
constraint checks the entire inherited subspace in the original open. -/
def compatibleLifts : Submodule Rat
    (Prod (OpenGroup (n+1) (Max.max T W)) (RelativeHomology Rat (cutPair T W) (n+1))) where
  carrier := {u | Membership.mem K (openHomologyMap (n+1) h u.1) /\
    relativeHomologyMap Rat (n+1) (fromPatch T W) u.2 =
      projectOlder n T W u.1}
  zero_mem' := by
    refine And.intro ?_ ?_
    next => simpa only [Prod.fst_zero, map_zero] using K.zero_mem
    next => simp only [Prod.fst_zero, Prod.snd_zero, map_zero]
  add_mem' := by
    intro x y hx hy
    refine And.intro ?_ ?_
    next =>
      change Membership.mem K (openHomologyMap (n+1) h (x.1 + y.1))
      rw [map_add]
      exact K.add_mem hx.1 hy.1
    next =>
      simp only [Prod.fst_add, Prod.snd_add, map_add, hx.2, hy.2]
  smul_mem' := by
    intro a x hx
    refine And.intro ?_ ?_
    next =>
      change Membership.mem K (openHomologyMap (n+1) h (HSMul.hSMul a x.1))
      rw [map_smul]
      exact K.smul_mem a hx.1
    next =>
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, hx.2]

def toParent : LinearMap (RingHom.id Rat) (compatibleLifts n h K) (OpenGroup (n+1) R) :=
  (openHomologyMap (n+1) h).comp
    ((LinearMap.fst Rat _ _).comp (compatibleLifts n h K).subtype)

def toOverlap : LinearMap (RingHom.id Rat) (compatibleLifts n h K)
    (OpenGroup n (Min.min T W)) :=
  (downMap (cutPair T W) n).comp
    ((LinearMap.snd Rat _ _).comp (compatibleLifts n h K).subtype)

/-- Every point in the next space has a compatible lift by construction. -/
def inheritedSpace := LinearMap.range (toOverlap n h K)

theorem parent_mem (u : compatibleLifts n h K) : Membership.mem K (toParent n h K u) :=
  u.property.1

theorem killed_both (y : OpenGroup n (Min.min T W))
    (hy : Membership.mem (inheritedSpace n h K) y) :
    openHomologyMap n (show Min.min T W <= T from inf_le_left) y = 0 /\
    openHomologyMap n (show Min.min T W <= W from inf_le_right) y = 0 := by
  refine Exists.elim hy fun u hu => ?_
  rw [<- hu]
  exact And.intro (downMap_killed (cutPair T W) n u.val.2)
    ((downMap_natural (fromPatch T W) n u.val.2).trans
      ((downMap_zero _ _ _).mpr (Exists.intro u.val.1 u.property.2.symm)))

variable (F : Module.Dual Rat (OpenGroup (n+1) R))

/-- Excluding the new patch leaves no nonzero reading among old lifts
that satisfy the inherited constraints. -/
def silentBefore : Prop :=
  forall w, Membership.mem K (openHomologyMap (n+1) (le_sup_right.trans h) w) ->
    F (openHomologyMap (n+1) (le_sup_right.trans h) w) = 0

/-- On every admissible lift the transferred functional has exactly
the original value, independently of the chosen representative. -/
def exactTransfer (G : Module.Dual Rat (OpenGroup n (Min.min T W))) : Prop :=
  forall u, G (toOverlap n h K u) = F (toParent n h K u)

theorem transfer_exists [ContractibleSpace T] (quiet : silentBefore n h K F) :
    Exists fun G => exactTransfer n h K F G := by
  let j := toOverlap n h K
  let f := F.comp (toParent n h K)
  have mem : Membership.mem (LinearMap.range j.dualMap) f := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro u hu
    have ct : ContractibleSpace (cutPair T W).fst := inferInstanceAs (ContractibleSpace T)
    have ht := trivial_successor (cutPair T W).fst n
    have za : u.val.2 = 0 := by
      refine Exists.elim ((downMap_zero (cutPair T W) n u.val.2).mp hu) fun d hd => ?_
      rw [<- hd, Subsingleton.elim d 0, map_zero]
    have zero : (relativeHomologyProjection Rat (before T W) (n+1)).hom u.val.1 = 0 :=
      u.property.2.symm.trans ((congrArg
        (relativeHomologyMap Rat (n+1) (fromPatch T W)) za).trans (map_zero _))
    refine Exists.elim ((relativeProjection_eq_zero_iff _ _ _).mp zero) fun y hy => ?_
    have eq : openHomologyMap (n+1) (le_sup_right.trans h) y = toParent n h K u :=
      (DFunLike.congr_fun (openHomologyMap_comp (n+1) le_sup_right h) y).trans
        (congrArg (openHomologyMap (n+1) h) hy)
    have ok := quiet y (by rw [eq]; exact parent_mem n h K u)
    exact (congrArg F eq.symm).trans ok
  refine Exists.elim mem fun G hg => Exists.intro G ?_
  exact fun u => DFunLike.congr_fun hg u

theorem compatible_of_union (d : OpenGroup (n+1) (Max.max T W))
    (hd : Membership.mem K (openHomologyMap (n+1) h d)) :
    Exists fun u : compatibleLifts n h K =>
      toParent n h K u = openHomologyMap (n+1) h d := by
  have hit := project_cut (show W <= Max.max T W from le_sup_right)
    (show T <= Max.max T W from le_sup_left) le_rfl (n+1) d
  refine Exists.elim hit fun a ha => ?_
  have id : openHomologyMap (n+1) (le_refl (Max.max T W)) = LinearMap.id := by
    unfold openHomologyMap homologyMap
    rw [show homOfLE (le_refl (Max.max T W)) = CategoryStruct.id _ from rfl,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id]
  rw [id] at ha
  exact Exists.intro (Subtype.mk (Prod.mk d a) (And.intro hd ha)) rfl

private theorem emptyTrivial (Z : TopCat.{0}) [IsEmpty Z] (n : Nat) :
    Subsingleton (Homology Rat Z n) := by
  have hz : Limits.IsZero (SingularChainComplex Rat Z) := by
    apply (Limits.IsZero.iff_id_eq_zero _).mpr
    apply HomologicalComplex.hom_ext
    intro i
    apply SSet.chainComplex_hom_ext
    intro s
    exact isEmptyElim ((Z.toSSetObjEquiv _) s Convexity.StdSimplex.barycenter)
  have h : Limits.IsZero (Homology Rat Z n) :=
    (HomologicalComplex.homologyFunctor _ _ n).map_isZero hz
  exact ModuleCat.isZero_iff_subsingleton.mp h

def hasPatchBasis (Y : TopCat.{0}) : Prop :=
  forall y : Y, forall O : Opens Y, Membership.mem O y ->
    Exists fun V : Opens Y => Membership.mem V y /\ ContractibleSpace V /\ V <= O

/-- Reduce a unit reading to the first patch where it can occur.
All competitors are tested after imposing K. -/
theorem find_step (basis : hasPatchBasis Y)
    (unit : Exists fun x => Membership.mem K x /\ F x = 1) :
    Exists fun T : Opens Y => ContractibleSpace T /\ Exists fun W : Opens Y =>
    Exists fun incl : Max.max T W <= R => silentBefore n incl K F /\
      Exists fun u : compatibleLifts n incl K => F (toParent n incl K u) = 1 := by
  classical
  let I := {V : Opens Y // ContractibleSpace V /\ V <= R}
  let V : I -> Opens Y := fun i => i.val
  have hv : forall i, V i <= R := fun i => i.property.2
  let B : Opens Y := Bot.bot
  have cover : forall y, Membership.mem R y ->
      Membership.mem B y \/ Exists fun i => Membership.mem (V i) y := by
    intro y hy
    refine Exists.elim (basis y R hy) fun T ht => Or.inr ?_
    exact Exists.intro (Subtype.mk T ht.2) ht.1
  let test (U : Opens Y) := Exists fun h : U <= R => Exists fun d =>
    Membership.mem K (openHomologyMap (n+1) h d) /\ F (openHomologyMap (n+1) h d) = 1
  obtain support : Exists fun s : Finset I => test (addPatches B V s) := by
    refine Exists.elim unit fun x hx => ?_
    refine Exists.elim (finite_open_carrier bot_le hv cover (n+1) x) fun s hs =>
      Exists.elim hs fun d hd => ?_
    exact Exists.intro s (Exists.intro (patches_le bot_le hv s)
      (Exists.intro d (by rw [hd]; exact hx)))
  refine Exists.elim support fun s hs => ?_
  induction s using Finset.induction_on with
  | empty =>
    simp only [addPatches, Finset.sup_empty, sup_bot_eq] at hs
    refine Exists.elim hs fun h hd => Exists.elim hd fun d val => ?_
    have e : IsEmpty ((Opens.toTopCat Y).obj B) :=
      { false := fun y => y.property }
    have sub : Subsingleton (OpenGroup (n+1) B) := emptyTrivial _ _
    have eq := val.2
    rw [Subsingleton.elim d 0, map_zero, map_zero] at eq
    exact False.elim (zero_ne_one eq)
  | @insert i t _ ih =>
    by_cases old : test (addPatches B V t)
    case pos => exact ih old
    rw [show addPatches B V (Insert.insert i t) = Max.max (V i) (addPatches B V t)
      by unfold addPatches; rw [Finset.sup_insert, sup_left_comm]] at hs
    refine Exists.elim hs fun h hd => Exists.elim hd fun d val => ?_
    refine Exists.intro (V i) (And.intro i.property.1 (Exists.intro (addPatches B V t)
      (Exists.intro h (And.intro ?_ ?_))))
    next =>
      intro w hw
      by_contra ne
      let f := openHomologyMap (n+1) (le_sup_right.trans h)
      refine old (Exists.intro (le_sup_right.trans h)
        (Exists.intro (HSMul.hSMul (Inv.inv (F (f w))) w) (And.intro ?_ ?_)))
      next =>
        rw [map_smul]
        exact K.smul_mem _ hw
      next =>
        rw [map_smul, map_smul, smul_eq_mul]
        exact (isUnit_iff_ne_zero.mpr ne).inv_mul_cancel
    next =>
      refine Exists.elim (compatible_of_union n h K d val.1) fun u hu => Exists.intro u ?_
      exact (congrArg F hu).trans val.2

end
end LegendreTensor.Hodge
