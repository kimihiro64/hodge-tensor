/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import RelativeCut

/-!
# The obstruction when adjoining a single contractible open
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

/-- The transported boundary is the image of the actual intersection cycle. -/
theorem boundary_map {P Q : TopPair.{0}} (f : Quiver.Hom P Q)
    (p : Nat) (hp : 0 < p) (a : RelativeHomology Rat P (2*p)) :
    homologyMap Rat (2*p-1) (TopPair.Hom.snd f) (lowerBoundary P p hp a) =
      lowerBoundary Q p hp (relativeHomologyMap Rat (2*p) f a) := by
  have eq := boundaryNatural (pairRowMap f) (relativeChainShortComplex_shortExact Rat P)
    (relativeChainShortComplex_shortExact Rat Q) (2*p) (2*p-1)
    (by change 2*p-1+1 = 2*p; omega)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) a

private theorem trivial_positive (V : TopCat.{0}) [ContractibleSpace V]
    (n : Nat) (pos : 0 < n) : Subsingleton (Homology Rat V n) := by
  have ex := singularChainComplex_exactAt_of_contractible Rat V n pos.ne'
  have z : IsZero (Homology Rat V n) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ex
  exact ModuleCat.isZero_iff_subsingleton.mp z

theorem boundary_onto (P : TopPair.{0}) [ContractibleSpace P.fst]
    (p : Nat) (hp : 0 < p) : Function.Surjective (lowerBoundary P p hp) := by
  have sub := trivial_positive P.fst (2*p-1) (by omega)
  have ex := startEx (relativeChainShortComplex_shortExact Rat P) (2*p) (2*p-1)
    (by change 2*p-1+1 = 2*p; omega)
  intro y
  have zero : homologyMap Rat (2*p-1) P.hom y = 0 := @Subsingleton.elim _ sub _ _
  exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex y).mp zero

theorem boundary_one_to_one (P : TopPair.{0}) [ContractibleSpace P.fst]
    (p : Nat) (hp : 0 < p) : Function.Injective (lowerBoundary P p hp) := by
  have sub := trivial_positive P.fst (2*p) (by omega)
  intro a b eq
  have h : lowerBoundary P p hp (a-b) = 0 := by rw [map_sub, eq, sub_self]
  refine Exists.elim ((lowerBoundary_zero_iff P p hp _).mp h) fun d hd => ?_
  apply sub_eq_zero.mp
  rw [<- hd, Subsingleton.elim d 0, map_zero]

/-- Replace relative 2p-cycles by honest cycles of degree 2p-1 on the overlap. -/
def overlapBoundary (P : TopPair.{0}) [ContractibleSpace P.fst] (p : Nat) (hp : 0 < p) :
    LinearEquiv (RingHom.id Rat) (RelativeHomology Rat P (2*p)) (Homology Rat P.snd (2*p-1)) :=
  LinearEquiv.ofBijective (lowerBoundary P p hp)
    (And.intro (boundary_one_to_one P p hp) (boundary_onto P p hp))

variable {Y : TopCat.{0}}

/-- Absolute homology on an open in the original space. -/
abbrev OpenGroup (n : Nat) (U : Opens Y) :=
  Homology Rat ((Opens.toTopCat Y).obj U) n

variable (p : Nat) (hp : 0 < p) (W V : Opens Y)

private abbrev older :=
  nestedPair (show W <= Max.max V W from le_sup_right)

private def enter : Quiver.Hom (cutPair V W) (older W V) :=
  cutMap le_sup_right le_sup_left

/-- A cycle in the overlap maps to the indicated absolute class modulo
the earlier open. The same overlap cycle can have several such lifts. -/
def matched (z : OpenGroup (2*p-1) (Min.min V W))
    (d : OpenGroup (2*p) (Max.max V W)) : Prop :=
  Exists fun a : RelativeHomology Rat (cutPair V W) (2*p) =>
    lowerBoundary (cutPair V W) p hp a = z /\
      relativeHomologyMap Rat (2*p) (enter W V) a =
        (relativeHomologyProjection Rat (older W V) (2*p)).hom d

/-- Every absolute reading can be performed on an actual overlap cycle. -/
theorem match_from_union (d : OpenGroup (2*p) (Max.max V W)) :
    Exists fun z => matched p hp W V z d := by
  have h := project_cut (show W <= Max.max V W from le_sup_right)
    (show V <= Max.max V W from le_sup_left) le_rfl (2*p) d
  refine Exists.elim h fun a ha => Exists.intro _ (Exists.intro a (And.intro rfl ?_))
  have id : openHomologyMap (2*p) (le_refl (Max.max V W)) = LinearMap.id := by
    unfold openHomologyMap homologyMap
    rw [show homOfLE (le_refl (Max.max V W)) = CategoryStruct.id _ from rfl,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id]
  rw [id] at ha
  exact ha

/-- The earlier open kills every overlap cycle so obtained. -/
theorem matched_killed {z : OpenGroup (2*p-1) (Min.min V W)}
    {d : OpenGroup (2*p) (Max.max V W)} (h : matched p hp W V z d) :
    openHomologyMap (2*p-1) (show Min.min V W <= W from inf_le_right) z = 0 := by
  refine Exists.elim h fun a ha => ?_
  rw [<- ha.1]
  exact (boundary_map (enter W V) p hp a).trans
    ((lowerBoundary_zero_iff _ _ _ _).mpr (Exists.intro d ha.2.symm))

variable [ContractibleSpace V]

/-- Exact image in the overlap, without a condition on the homology
of the earlier union or on the intersection. -/
theorem matched_iff (z : OpenGroup (2*p-1) (Min.min V W)) :
    (Exists fun d => matched p hp W V z d) <->
    openHomologyMap (2*p-1) (show Min.min V W <= W from inf_le_right) z = 0 := by
  constructor
  next => exact fun h => Exists.elim h fun _ hd => matched_killed p hp W V hd
  intro zero
  have ct : ContractibleSpace (cutPair V W).fst := inferInstanceAs (ContractibleSpace V)
  let e := overlapBoundary (cutPair V W) p hp
  let a := e.symm z
  have eq : lowerBoundary (cutPair V W) p hp a = z := e.apply_symm_apply z
  have h : lowerBoundary (older W V) p hp
      (relativeHomologyMap Rat (2*p) (enter W V) a) = 0 := by
    refine (boundary_map (enter W V) p hp a).symm.trans ?_
    rw [eq]
    exact zero
  refine Exists.elim ((lowerBoundary_zero_iff _ _ _ _).mp h) fun d hd => ?_
  exact Exists.intro d (Exists.intro a (And.intro eq hd.symm))

/-- A functional on the union that vanishes on the earlier open
can be read on the overlap. Different choices give the same values
on the kernel computed in matched_iff. -/
def overlapReading (F : Module.Dual Rat (OpenGroup (2*p) (Max.max V W)))
    (b : Module.Dual Rat (OpenGroup (2*p-1) (Min.min V W))) : Prop :=
  forall z d, matched p hp W V z d -> b z = F d

set_option maxHeartbeats 1100000 in
theorem read_overlap (F : Module.Dual Rat (OpenGroup (2*p) (Max.max V W)))
    (prev : forall y, F
      (openHomologyMap (2*p) (show W <= Max.max V W from le_sup_right) y) = 0) :
    Exists fun b => overlapReading p hp W V F b := by
  let P := older W V
  let g := (relativeHomologyProjection Rat P (2*p)).hom
  have mem : Membership.mem (LinearMap.range g.dualMap) F := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro d hd
    refine Exists.elim ((relativeProjection_eq_zero_iff P _ d).mp hd) fun y hy => ?_
    exact (congrArg F hy.symm).trans (prev y)
  refine Exists.elim mem fun f hf => ?_
  have ct : ContractibleSpace (cutPair V W).fst := inferInstanceAs (ContractibleSpace V)
  let e := overlapBoundary (cutPair V W) p hp
  let j := relativeHomologyMap Rat (2*p) (enter W V)
  refine Exists.intro (f.comp (j.comp e.symm.toLinearMap)) ?_
  intro z d hd
  refine Exists.elim hd fun a ha => ?_
  have val : e a = z := ha.1
  change f (j (e.symm z)) = F d
  rw [<- val, e.symm_apply_apply]
  exact (congrArg f ha.2).trans (DFunLike.congr_fun hf d)

/-- The new period vanishes exactly when one earlier functional
reproduces all intersection readings. -/
theorem overlap_split_iff (F : Module.Dual Rat (OpenGroup (2*p) (Max.max V W)))
    (b : Module.Dual Rat (OpenGroup (2*p-1) (Min.min V W)))
    (read : overlapReading p hp W V F b) :
    (Exists fun g : Module.Dual Rat (OpenGroup (2*p-1) W) => forall z,
      b z = g (openHomologyMap (2*p-1) (show Min.min V W <= W from inf_le_right) z)) <->
    forall d, F d = 0 := by
  constructor
  next =>
    intro h d
    refine Exists.elim h fun g hg => Exists.elim (match_from_union p hp W V d) fun z hz => ?_
    rw [<- read z d hz, hg, matched_killed p hp W V hz, map_zero]
  next =>
    intro zero
    let j := openHomologyMap (2*p-1) (show Min.min V W <= W from inf_le_right)
    have mem : Membership.mem (LinearMap.range j.dualMap) b := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro z hz
      refine Exists.elim ((matched_iff p hp W V z).mpr hz) fun d hd => ?_
      exact (read z d hd).trans (zero d)
    refine Exists.elim mem fun g hg => Exists.intro g ?_
    exact fun z => (DFunLike.congr_fun hg z).symm

end
end LegendreTensor.Hodge
