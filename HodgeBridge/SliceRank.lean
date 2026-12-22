/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import MovingPatch

/-!
# The exact number of linear coordinates on a marked level
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

local macro "sliceSpec" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme "\u0393SpecIso")

variable (X : CycleBase) (O : X.left.Opens)

private def scalarSection (a : Complex) : LocalSection X O :=
  let s := X.hom.appTop ((sliceSpec (CommRingCat.of Complex)).inv a)
  X.left.presheaf.map (homOfLE (show O <= Top.top from le_top)).op s

private theorem scalar_value (a : Complex) (z : ComplexPoint X)
    (hz : Membership.mem (Point.overOpen (X := X) O) z) :
    Point.evaluate O (scalarSection X O a) z = a := by
  let e := sliceSpec (CommRingCat.of Complex)
  unfold scalarSection
  rw [<- Point.evaluate_res (show O <= Top.top from le_top) _ z hz,
    evaluate_top_eq_appTop]
  change e.hom ((CategoryStruct.comp X.hom.appTop z.left.appTop) (e.inv a)) = a
  have triangle : CategoryStruct.comp z.left X.hom =
      CategoryStruct.id (Spec (CommRingCat.of Complex)) := Over.w z
  rw [<- Scheme.Hom.comp_appTop, triangle, Scheme.Hom.id_appTop]
  simp

variable (V : Opens (TopCat.of (ComplexPoint X)))
    (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)

variable {n : Nat} (s : Fin n -> LocalSection X O)

def sectionRow (y : V) : Fin n -> Complex := fun i => Point.evaluate O (s i) y.val

def rowSpan (S : Set V) :=
  Submodule.span Complex (Set.image (sectionRow X O V s) S)

/-- A shared list of m scalar coordinates suffices for a set of
rows. The decoder is fixed while the code depends on the point. -/
def rowCode (S : Set V) (m : Nat) : Prop :=
  Exists fun L : LinearMap (RingHom.id Complex) (Fin m -> Complex) (Fin n -> Complex) =>
    forall y : V, Membership.mem S y -> Exists fun a => L a = sectionRow X O V s y

theorem row_price (S : Set V) (m : Nat) (code : rowCode X O V s S m) :
    Module.finrank Complex (rowSpan X O V s S) <= m := by
  refine Exists.elim code fun L hl => ?_
  have sub : rowSpan X O V s S <= LinearMap.range L := by
    apply Submodule.span_le.mpr
    intro x hx
    refine Exists.elim hx fun y hy => ?_
    rw [<- hy.2]
    exact hl y hy.1
  exact (Submodule.finrank_mono sub).trans
    ((LinearMap.finrank_range_le L).trans_eq (Module.finrank_fin_fun Complex))

theorem row_attained (S : Set V) :
    rowCode X O V s S (Module.finrank Complex (rowSpan X O V s S)) := by
  let W := rowSpan X O V s S
  let e := (Module.finBasis Complex W).equivFun
  refine Exists.intro (W.subtype.comp e.symm.toLinearMap) ?_
  intro y hy
  let v : W := Subtype.mk (sectionRow X O V s y)
    (Submodule.subset_span (Exists.intro y (And.intro hy rfl)))
  exact Exists.intro (e v) (congrArg W.subtype (e.symm_apply_apply v))

private def assemble (L : Module.Dual Complex (Fin n -> Complex)) : LocalSection X O :=
  Finset.univ.sum (fun i => s i * scalarSection X O (L (fun j => if i = j then 1 else 0)))

include inside in
private theorem assemble_value (L : Module.Dual Complex (Fin n -> Complex)) (y : V) :
    Point.evaluate O (assemble X O s L) y.val = L (sectionRow X O V s y) := by
  rw [<- rimEval_value X O V inside y, assemble, map_sum]
  refine Eq.trans ?_ (LinearMap.pi_apply_eq_sum_univ L (sectionRow X O V s y)).symm
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, rimEval_value, rimEval_value, scalar_value X O _ _ (inside y)]
  rfl

set_option maxHeartbeats 1500000 in
include inside in
/-- A single missing coordinate gives one regular equation. The
comparison uses the actual span on the larger set, allowing redundant
sections and arbitrarily many relations on the ambient variety. -/
theorem row_equation (S T : Set V) (sub : S <= T)
    (less : Module.finrank Complex (rowSpan X O V s S) <
      Module.finrank Complex (rowSpan X O V s T)) :
    Exists fun f : LocalSection X O =>
      (forall y : V, Membership.mem S y -> Point.evaluate O f y.val = 0) /\
        Exists fun y : V => Membership.mem T y /\ Not (Point.evaluate O f y.val = 0) := by
  let W := rowSpan X O V s T
  let P := rowSpan X O V s S
  have le : P <= W := Submodule.span_mono (Set.image_mono sub)
  have lt : P.comap W.subtype < Top.top := by
    refine lt_of_le_not_ge le_top ?_
    intro bad
    have rev : W <= P := fun x hx => bad (show Membership.mem
      (Top.top : Submodule Complex W) (Subtype.mk x hx : W) from Submodule.mem_top)
    exact (not_lt_of_ge (Submodule.finrank_mono rev)) less
  refine Exists.elim (Submodule.exists_le_ker_of_lt_top _ lt) fun l hl =>
    Exists.elim (LinearMap.exists_extend l) fun L hL =>
    Exists.intro (assemble X O s L) (And.intro ?_ ?_)
  next =>
    intro y hy
    rw [assemble_value X O V inside]
    have mem : Membership.mem P (sectionRow X O V s y) :=
      Submodule.subset_span (Exists.intro y (And.intro hy rfl))
    let a : W := Subtype.mk _ (le mem)
    exact (DFunLike.congr_fun hL a).trans (LinearMap.mem_ker.mp (hl.2 (show
      Membership.mem (P.comap W.subtype) a from mem)))
  next =>
    by_contra! miss
    have all : W <= LinearMap.ker L := by
      apply Submodule.span_le.mpr
      intro x hx
      refine Exists.elim hx fun y hy => ?_
      rw [<- hy.2]
      exact LinearMap.mem_ker.mpr ((assemble_value X O V inside s L y).symm.trans (miss y hy.1))
    apply hl.1
    apply LinearMap.ext
    intro a
    exact (DFunLike.congr_fun hL a).symm.trans (LinearMap.mem_ker.mp (all a.property))

end
end LegendreTensor.Hodge
