/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LevelTransport
import OpenIntersection

/-!
# The same ambient class on each smaller union
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

local macro "quotientNat" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.coker "\u03c0")

set_option backward.isDefEq.respectTransparency false in
private theorem projection_map {P Q : TopPair.{0}} (f : Quiver.Hom P Q)
    (n : Nat) (d : Homology Rat P.fst n) :
    relativeHomologyMap Rat n f ((relativeHomologyProjection Rat P n).hom d) =
      (relativeHomologyProjection Rat Q n).hom
        (homologyMap Rat n (TopPair.Hom.fst f) d) := by
  let h := (chainPairFunctor Rat).map f
  have eq : CategoryStruct.comp (Arrow.Hom.right h) (relativeChainProjection Rat Q) =
      CategoryStruct.comp (relativeChainProjection Rat P) ((relativeChainFunctor Rat).map f) :=
    (quotientNat (ChainCategory Rat)).naturality h
  have e := congrArg (induced n) eq
  rw [induced_comp, induced_comp] at e
  exact DFunLike.congr_fun e.symm d

section Matching

variable {Y : TopCat.{0}} (p : Nat) (hp : 0 < p) (U V W : Opens Y)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A local overlap class gives the same match on a larger patch. -/
theorem matched_enlarge (le : W <= V)
    (w : OpenGroup (2*p-1) (Min.min W U)) (d : OpenGroup (2*p) (Max.max W U))
    (h : matched p hp U W w d) :
    matched p hp U V (openHomologyMap (2*p-1) (inf_le_inf le le_rfl) w)
      (openHomologyMap (2*p) (sup_le_sup le le_rfl) d) := by
  let i : U <= Max.max V U := le_sup_right
  let j : U <= Max.max W U := le_sup_right
  let m : Quiver.Hom (cutPair W U) (cutPair V U) :=
    openInclusionPairMap Y (homOfLE inf_le_left) (homOfLE inf_le_left)
      (homOfLE le) (homOfLE (inf_le_inf le le_rfl))
  let r : Quiver.Hom (nestedPair j) (nestedPair i) :=
    openInclusionPairMap Y (homOfLE i) (homOfLE j)
      (homOfLE (sup_le_sup le le_rfl)) (homOfLE le_rfl)
  refine Exists.elim h fun c hc =>
    Exists.intro (relativeHomologyMap Rat (2*p) m c) (And.intro ?_ ?_)
  next =>
    rw [<- hc.1]
    exact (boundary_map m p hp c).symm
  next =>
    have eq : CategoryStruct.comp m (cutMap i le_sup_left) =
        CategoryStruct.comp (cutMap j le_sup_left) r := rfl
    have e : relativeHomologyMap Rat (2*p) (cutMap j le_sup_left) c =
        (relativeHomologyProjection Rat (nestedPair j) (2*p)).hom d := hc.2
    change relativeHomologyMap Rat (2*p) (cutMap i le_sup_left)
      (relativeHomologyMap Rat (2*p) m c) = _
    rw [<- LinearMap.comp_apply, <- relativeHomologyMap_comp, eq,
      relativeHomologyMap_comp, LinearMap.comp_apply, e]
    exact projection_map r _ d

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The only ambiguity when the overlap is fixed lies in the old open. -/
theorem matched_difference [ContractibleSpace V] (w : OpenGroup (2*p-1) (Min.min V U))
    (d e : OpenGroup (2*p) (Max.max V U))
    (a : matched p hp U V w d) (b : matched p hp U V w e) :
    Exists fun h : OpenGroup (2*p) U =>
      openHomologyMap (2*p) (show U <= Max.max V U from le_sup_right) h = d - e := by
  let P := nestedPair (show U <= Max.max V U from le_sup_right)
  have ct : ContractibleSpace (cutPair V U).fst := inferInstanceAs (ContractibleSpace V)
  refine Exists.elim a fun x hx => Exists.elim b fun y hy => ?_
  have equal := boundary_one_to_one (cutPair V U) p hp (hx.1.trans hy.1.symm)
  subst y
  have eq : (relativeHomologyProjection Rat P (2*p)).hom d =
      (relativeHomologyProjection Rat P (2*p)).hom e := hx.2.symm.trans hy.2
  have zero : (relativeHomologyProjection Rat P (2*p)).hom (d - e) = 0 := by
    rw [map_sub, eq, sub_self]
  exact (relativeProjection_eq_zero_iff P _ _).mp zero

end Matching

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

variable (A : Closeds X.left) (z : X.left) (a : linkClass X p (Min.min V U))

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5600 in
set_option backward.isDefEq.respectTransparency false in
/-- Every fixed lift on a contractible chart actually has an absolute
representative on the old open joined to any smaller neighborhood. -/
theorem fixedLift.on_union [ContractibleSpace V] (y : V) (b : outsideImage X p A)
    (lift : fixedLift X p hp U V A a y b)
    (N : Opens (TopCat.of (ComplexPoint X))) (hy : Membership.mem N y.val) :
    Exists fun d : OpenGroup (2*p) (Max.max N U) =>
      openHomologyMap (2*p) (show Max.max N U <= Top.top from le_top) d = b.val := by
  let M := Min.min (Min.min N V) (outside X A)
  have m : Membership.mem M y.val := And.intro (And.intro hy y.property) lift.1
  refine Exists.elim (exists_contractibleOpen_le X y.val M m) fun W hw => ?_
  have ct : ContractibleSpace W := hw.2.1
  let le : W <= V := hw.2.2.trans (inf_le_left.trans inf_le_right)
  let sub : W <= N := hw.2.2.trans (inf_le_left.trans inf_le_left)
  let i := sup_le_sup le (le_refl U)
  let j := sup_le_sup sub (le_refl U)
  let t := inf_le_inf le (le_refl U)
  refine Exists.elim (lift.2 W hw.1 (hw.2.2.trans inf_le_right) le) fun w h =>
    Exists.elim h.2.2.1 fun d hd =>
    Exists.elim ((matched_iff p hp U W w).mpr h.2.1) fun e he =>
    Exists.elim (matched_difference p hp U V (openHomologyMap (2*p-1) t w) d
      (openHomologyMap (2*p) i e) hd.1 (matched_enlarge p hp U V W le w e he)) fun r hr => ?_
  let k : U <= Max.max N U := le_sup_right
  let l : U <= Max.max V U := le_sup_right
  refine Exists.intro (openHomologyMap (2*p) k r + openHomologyMap (2*p) j e) ?_
  have eq : openHomologyMap (2*p) l r + openHomologyMap (2*p) i e = d :=
    eq_sub_iff_add_eq.mp hr
  rw [map_add, <- hd.2]
  have step := congrArg (openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top)) eq
  rw [map_add] at step
  refine Eq.trans ?_ step
  refine congr (congrArg (fun x y : PeriodDomain X p => x + y) ?_) ?_
  next => exact ((DFunLike.congr_fun (openHomologyMap_comp (2*p) k le_top) r).symm.trans
      (DFunLike.congr_fun (openHomologyMap_comp (2*p) l le_top) r))
  next => exact ((DFunLike.congr_fun (openHomologyMap_comp (2*p) j le_top) e).symm.trans
      (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) e))

end
end LegendreTensor.Hodge
