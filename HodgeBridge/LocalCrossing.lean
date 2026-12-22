/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import WitnessSupport

/-!
# Crossing the complement of a clean stratum inside an analytic open
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

private theorem pure_cut {Y : TopCat.{0}} (S : Closeds Y) (T : Opens Y)
    (n : Nat) (zero : IsZero (ModuleCat.of Rat (RelativeCohomology Rat
      (neighborhoodSupportComplementPair (T : Set Y) (S : Set Y)) n))) :
    Subsingleton (RelativeHomology Rat (cutPair T S.compl) n) := by
  let e := ((HomologicalComplex.homologyFunctor (ModuleCat Rat) (ComplexShape.up Nat) n).mapIso
    (HomologicalComplex.linearDualIso ((relativeChainFunctor Rat).mapIso
      (openIntersectionPairIsoSupportComplement Y (S : Set Y) S.isClosed T).symm))).toLinearEquiv
  have sub : Subsingleton (RelativeCohomology Rat
      (neighborhoodSupportComplementPair (T : Set Y) (S : Set Y)) n) :=
    ModuleCat.isZero_iff_subsingleton.mp zero
  have ss : Subsingleton (RelativeCohomology Rat (cutPair T S.compl) n) := by
    constructor
    intro a b
    exact e.injective (sub.elim _ _)
  constructor
  intro a b
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff Rat _).mp
  intro f
  refine Exists.elim ((relativeCohomologyEquivDualHomology Rat (cutPair T S.compl) n).surjective f)
    fun c hc => ?_
  rw [<- hc, ss.elim c 0, map_zero]
  rfl

private theorem empty_mass (Y : TopCat.{0}) [IsEmpty Y] :
    Subsingleton (Homology Rat Y 0) := by
  have hz : Limits.IsZero (SingularChainComplex Rat Y) := by
    apply (Limits.IsZero.iff_id_eq_zero _).mpr
    apply HomologicalComplex.hom_ext
    intro i
    apply SSet.chainComplex_hom_ext
    intro a
    exact isEmptyElim ((Y.toSSetObjEquiv _) a Convexity.StdSimplex.barycenter)
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((HomologicalComplex.homologyFunctor _ _ 0).map_isZero hz)

local macro "degreeZeroAug" : term =>
  return Lean.mkIdent (Lean.Name.str `TopCat "singularHomology\u2080\u03b5")

section Separate

variable {Y : TopCat.{0}}

private theorem unit_point (P : Opens Y) (hit : Set.Nonempty (P : Set Y)) :
    Exists fun a : OpenGroup 0 P => totalH ((Opens.toTopCat Y).obj P) a = 1 := by
  refine Exists.elim hit fun y hy => ?_
  let u : (Opens.toTopCat Y).obj P := Subtype.mk y hy
  exact Exists.intro (pointH _ u) (point_total _ u)

private theorem unit_map {P Q : Opens Y} (le : P <= Q) (a : OpenGroup 0 P)
    (one : totalH ((Opens.toTopCat Y).obj P) a = 1) :
    totalH ((Opens.toTopCat Y).obj Q) (openHomologyMap 0 le a) = 1 :=
  (total_natural _ ((Opens.toTopCat Y).map (homOfLE le)) a).trans one

set_option maxHeartbeats 1000000 in
private theorem join_sides (W D P Q E : Opens Y) (cover : Max.max P Q = Min.min W D)
    (small : E <= W) (ct : ContractibleSpace E)
    (inj : Function.Injective (openHomologyMap 0 (show Min.min W D <= W from inf_le_left)))
    (a : Set.Nonempty ((Min.min E P : Opens Y) : Set Y))
    (b : Set.Nonempty ((Min.min E Q : Opens Y) : Set Y)) :
    Set.Nonempty ((Min.min P Q : Opens Y) : Set Y) := by
  let A := Min.min E P
  let B := Min.min E Q
  let i : P <= Max.max P Q := le_sup_left
  let j : Q <= Max.max P Q := le_sup_right
  let h : Max.max P Q <= W := cover.le.trans inf_le_left
  let m : A <= P := inf_le_right
  let n : B <= Q := inf_le_right
  let u : A <= E := inf_le_left
  let v : B <= E := inf_le_left
  refine Exists.elim (unit_point A a) fun x hx => Exists.elim (unit_point B b) fun y hy => ?_
  have eq : openHomologyMap 0 u x = openHomologyMap 0 v y := by
    let T := (Opens.toTopCat Y).obj E
    have path : PathConnectedSpace T := inferInstanceAs (PathConnectedSpace E)
    have id : Function.Injective (totalH T) :=
      (ModuleCat.mono_iff_injective (degreeZeroAug T (ModuleCat.of Rat Rat))).mp
        (by infer_instance)
    exact id ((unit_map u x hx).trans (unit_map v y hy).symm)
  have pass : Function.Injective (openHomologyMap 0 h) := by
    suffices all : forall l : Max.max P Q <= W, Function.Injective (openHomologyMap 0 l) from all h
    rw [cover]
    exact fun _ => inj
  have agree : openHomologyMap 0 i (openHomologyMap 0 m x) =
      openHomologyMap 0 j (openHomologyMap 0 n y) := by
    apply pass
    refine (DFunLike.congr_fun (openHomologyMap_comp 0 i h) _).symm.trans ?_
    refine (DFunLike.congr_fun (openHomologyMap_comp 0 m (i.trans h)) x).symm.trans ?_
    refine (DFunLike.congr_fun (openHomologyMap_comp 0 u small) x).trans ?_
    refine (congrArg (openHomologyMap 0 small) eq).trans ?_
    refine (DFunLike.congr_fun (openHomologyMap_comp 0 v small) y).symm.trans ?_
    exact (DFunLike.congr_fun (openHomologyMap_comp 0 n (j.trans h)) y).trans
      (DFunLike.congr_fun (openHomologyMap_comp 0 j h) _)
  refine Exists.elim (common_open_lift 0 P Q _ _ agree) fun t ht => ?_
  by_contra none
  let T := (Opens.toTopCat Y).obj (Min.min P Q)
  have empty : IsEmpty T := IsEmpty.mk (fun z => none (Exists.intro z.val z.property))
  have one := unit_map m x hx
  rw [<- ht.1, (empty_mass T).elim t 0, map_zero, map_zero] at one
  exact zero_ne_one one

private theorem inject_at (W D E : Opens Y) (h : Min.min W D = Min.min W E)
    (van : Subsingleton (RelativeHomology Rat (cutPair W E) 1)) :
    Function.Injective (openHomologyMap 0 (show Min.min W D <= W from inf_le_left)) := by
  suffices inj : forall j : Min.min W D <= W, Function.Injective (openHomologyMap 0 j) from inj _
  rw [h]
  intro _
  exact injective_of_relative_vanishing (cutPair W E) 0 van

end Separate

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p k : Nat) (A : Closeds X.left) (z : X.left) (v : AmbientClass X (2*p))
    (clean : cleanComponent X p k v A z) (pos : 0 < k)

set_option maxHeartbeats 1400000 in
include clean in
private theorem small_inj (R : Opens (TopCat.of (ComplexPoint X))) (sub : R <= outside X A)
    (y : ComplexPoint X) (hy : Membership.mem R y) :
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) => W <= R /\ Membership.mem W y /\
      Function.Injective (openHomologyMap 0
        (show Min.min W (away X A z) <= W from inf_le_left)) := by
  by_cases mem : Membership.mem (cycleComponentSupport X z) y
  next =>
    have smooth : Membership.mem (cycleComponentSmoothSupportAmbientOpen X z) y :=
      fun bad => (sub hy).2 (clean.2.2.2.1 bad)
    refine Exists.elim (cycleComponentSmoothSupport_exists_relativeCohomology_vanishing
      X z clean.2.1 y mem smooth R hy) fun W hw =>
      Exists.intro W (And.intro hw.1 (And.intro hw.2.1 ?_))
    have eq : Min.min W (away X A z) =
        Min.min W (cycleComponentAnalyticClosedSupport X z).compl := by
      apply le_antisymm
      next => exact fun _ h => And.intro h.1 (fun a => h.2.2 (Or.inr a))
      next => exact fun _ h => And.intro h.1 (And.intro trivial
        (fun a => Or.elim a (sub (hw.1 h.1)).2 h.2))
    have van := pure_cut (Y := TopCat.of (ComplexPoint X))
      (cycleComponentAnalyticClosedSupport X z) W 1 (hw.2.2 _ (by omega))
    exact inject_at (Y := TopCat.of (ComplexPoint X)) W (away X A z)
      (cycleComponentAnalyticClosedSupport X z).compl eq van
  next =>
    let W := Min.min R (away X A z)
    have hit : Membership.mem W y :=
      And.intro hy (And.intro trivial (fun h => Or.elim h (sub hy).2 mem))
    refine Exists.intro W (And.intro inf_le_left (And.intro hit ?_))
    have eq : Min.min W (away X A z) = W := inf_eq_left.mpr inf_le_right
    suffices inj : forall j : Min.min W (away X A z) <= W,
        Function.Injective (openHomologyMap 0 j) from inj _
    rw [eq]
    intro l
    have id : openHomologyMap 0 l = LinearMap.id := by
      unfold openHomologyMap homologyMap
      rw [show homOfLE l = CategoryStruct.id _ from rfl,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id]
    rw [id]
    exact Function.injective_id

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
include clean pos in
/-- The smooth stratum inside the current open does not separate
any preconnected analytic open in that domain. -/
theorem away_connected (R : Opens (TopCat.of (ComplexPoint X))) (sub : R <= outside X A)
    (conn : IsPreconnected (R : Set (ComplexPoint X))) :
    IsPreconnected ((Min.min R (away X A z) : Opens (TopCat.of (ComplexPoint X))) :
      Set (ComplexPoint X)) := by
  intro u w hu hw cover a b
  let D := away X A z
  let B := Min.min R D
  let U : Opens (TopCat.of (ComplexPoint X)) := Opens.mk u hu
  let V : Opens (TopCat.of (ComplexPoint X)) := Opens.mk w hw
  let P := Min.min B U
  let Q := Min.min B V
  let M := closure (P : Set (ComplexPoint X))
  let N := closure (Q : Set (ComplexPoint X))
  have full : (R : Set (ComplexPoint X)) <= Max.max M N := by
    intro t ht
    rw [show Max.max M N = closure (Union.union (P : Set (ComplexPoint X))
      (Q : Set (ComplexPoint X))) from closure_union.symm]
    apply mem_closure_iff.mpr
    intro O ho toO
    let F := Min.min R (Opens.mk O ho)
    refine Exists.elim (away_meets X p k A z v clean pos F (inf_le_left.trans sub)
      t (And.intro ht toO)) fun y h => Exists.intro y (And.intro h.1.2 ?_)
    have hit : Membership.mem B y := And.intro h.1.1 h.2
    exact Or.elim (cover hit) (fun r => Or.inl (And.intro hit r))
      (fun r => Or.inr (And.intro hit r))
  have left : Set.Nonempty (Inter.inter (R : Set (ComplexPoint X)) M) :=
    Exists.elim a fun y h => Exists.intro y (And.intro h.1.1 (subset_closure h))
  have right : Set.Nonempty (Inter.inter (R : Set (ComplexPoint X)) N) :=
    Exists.elim b fun y h => Exists.intro y (And.intro h.1.1 (subset_closure h))
  refine Exists.elim (isPreconnected_closed_iff.mp conn M N isClosed_closure isClosed_closure
    full left right) fun y hy => Exists.elim (small_inj X p k A z v clean R sub y hy.1)
    fun W hW => Exists.elim (exists_contractibleOpen_le X y W hW.2.1) fun E he => ?_
  let L := Min.min W P
  let H := Min.min W Q
  have same : Max.max L H = Min.min W D := by
    apply le_antisymm
    next =>
      exact fun _ h => Or.elim h (fun e => And.intro e.1 e.2.1.2)
        (fun e => And.intro e.1 e.2.1.2)
    next =>
      intro t h
      have hB : Membership.mem B t := And.intro (hW.1 h.1) h.2
      exact Or.elim (cover hB) (fun e => Or.inl (And.intro h.1 (And.intro hB e)))
        (fun e => Or.inr (And.intro h.1 (And.intro hB e)))
  have a' := mem_closure_iff.mp hy.2.1 E E.isOpen he.1
  have b' := mem_closure_iff.mp hy.2.2 E E.isOpen he.1
  refine Exists.elim (join_sides W D L H E same he.2.2 he.2.1 hW.2.2 ?_ ?_)
    fun t ht => Exists.intro t (And.intro ht.1.2.1 (And.intro ht.1.2.2 ht.2.2.2))
  next =>
    exact Exists.elim a' fun t h => Exists.intro t (And.intro h.1 (And.intro (he.2.2 h.1) h.2))
  next =>
    exact Exists.elim b' fun t h => Exists.intro t (And.intro h.1 (And.intro (he.2.2 h.1) h.2))

end
end LegendreTensor.Hodge
