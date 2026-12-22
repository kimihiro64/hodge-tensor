/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CarrierPrice

/-!
# Interpolation products on the exceptional set
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

local macro "anchorSpec" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme "\u0393SpecIso")

variable (X : CycleBase) (O : X.left.Opens)

private def scalarSection (a : Complex) : LocalSection X O :=
  let s := X.hom.appTop ((anchorSpec (CommRingCat.of Complex)).inv a)
  X.left.presheaf.map (homOfLE (show O <= Top.top from le_top)).op s

private theorem scalar_value (a : Complex) (z : ComplexPoint X)
    (hz : Membership.mem (Point.overOpen (X := X) O) z) :
    Point.evaluate O (scalarSection X O a) z = a := by
  let e := anchorSpec (CommRingCat.of Complex)
  unfold scalarSection
  rw [<- Point.evaluate_res (show O <= Top.top from le_top) _ z hz,
    evaluate_top_eq_appTop]
  change e.hom ((CategoryStruct.comp X.hom.appTop z.left.appTop) (e.inv a)) = a
  have triangle : CategoryStruct.comp z.left X.hom =
      CategoryStruct.id (Spec (CommRingCat.of Complex)) := Over.w z
  rw [<- Scheme.Hom.comp_appTop, triangle, Scheme.Hom.id_appTop]
  simp

variable [IsProjective X.hom] (V : Opens (TopCat.of (ComplexPoint X)))
    (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)

include inside in
private theorem factor_pair (aff : IsAffineOpen O) (x y : V) (diff : Not (x = y)) :
    Exists fun g : LocalSection X O =>
      rimEval X O V inside x g = 1 /\ rimEval X O V inside y g = 0 := by
  refine Exists.elim (separate_section X O V inside aff x y diff) fun f hf => ?_
  let b := Point.evaluate O f y.val
  let a := Point.evaluate O f x.val
  have nz : Not (a - b = 0) := sub_ne_zero.mpr hf
  refine Exists.intro ((f - scalarSection X O b) * scalarSection X O (Inv.inv (a-b)))
    (And.intro ?_ ?_)
  next =>
    rw [map_mul, map_sub, rimEval_value, rimEval_value, rimEval_value,
      scalar_value X O _ _ (inside x), scalar_value X O _ _ (inside x)]
    exact (div_eq_mul_inv (a-b) (a-b)).symm.trans (div_self nz)
  next =>
    rw [map_mul, map_sub, rimEval_value, rimEval_value, scalar_value X O _ _ (inside y)]
    simp only [b, sub_self, zero_mul]

set_option maxHeartbeats 1400000 in
include inside in
private theorem product_table (aff : IsAffineOpen O) (b : V) (n : Nat)
    (a : Fin n -> V) (inj : Function.Injective a) (away : forall i, Not (a i = b)) :
    Exists fun s : Fin n -> LocalSection X O =>
      (forall i, rimEval X O V inside b (s i) = 0) /\
        forall i j, rimEval X O V inside (a i) (s j) = if j = i then 1 else 0 := by
  classical
  let h (i : Fin n) := factor_pair X O V inside aff (a i) b (away i)
  have sep (i j : Fin n) : Exists fun g : LocalSection X O =>
      rimEval X O V inside (a i) g = 1 /\
        (Not (i = j) -> rimEval X O V inside (a j) g = 0) := by
    by_cases e : i = j
    next => exact Exists.intro 1 (And.intro (map_one _) (fun ne => (ne e).elim))
    next =>
      refine Exists.elim (factor_pair X O V inside aff (a i) (a j) (fun eq => e (inj eq)))
        fun g hg => Exists.intro g (And.intro hg.1 (fun _ => hg.2))
  let s (i : Fin n) := (h i).choose * Finset.univ.prod (fun j => (sep i j).choose)
  refine Exists.intro s (And.intro ?_ ?_)
  next =>
    intro i
    dsimp only [s]
    rw [map_mul, (h i).choose_spec.2, zero_mul]
  next =>
    intro i j
    dsimp only [s]
    rw [map_mul, map_prod]
    by_cases e : j = i
    next =>
      subst j
      rw [ite_eq_left rfl, (h i).choose_spec.1, one_mul]
      exact Finset.prod_eq_one (fun k _ => (sep i k).choose_spec.1)
    next =>
      rw [ite_eq_right e, Finset.prod_eq_zero
        (f := fun k => rimEval X O V inside (a i) (sep j k).choose) (Finset.mem_univ i) ((sep j i).choose_spec.2 e), mul_zero]

variable [IsIntegral X.left] [Smooth X.hom] (A : Closeds X.left) (z : X.left)
    (U : Opens (TopCat.of (ComplexPoint X))) (x : ComplexPoint X)
    (full : fullGerm X A z U x) (hx : Membership.mem V x) (below : Order.coheight z < dim X.left)

set_option maxHeartbeats 1200000 in
include full hx below in
private theorem many_rows :
    Set.Infinite {y : ComplexPoint X | Membership.mem V y /\
      Membership.mem (exceptionSet X A U) y /\ Not (y = x)} := by
  let L := {y : ComplexPoint X | Membership.mem V y /\
    Membership.mem (exceptionSet X A U) y /\ Not (y = x)}
  intro h
  let S := insert x L
  have fin : S.Finite := Set.Finite.insert x h
  let F := Point.underlying (X := X) (R := Complex)
  have closed : IsClosed (Set.image F S) := by
    rw [Set.image_eq_iUnion]
    exact fin.isClosed_biUnion (fun y _ => underlying_closed y)
  let D : Closeds X.left := Closeds.mk _ closed
  have miss : Not (Membership.mem (D : Set X.left) z) := by
    intro hit
    refine Exists.elim hit fun y hy => ?_
    have eq := SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
      (f := X.hom) (d := dim X.left) _ (underlying_closed y)
    exact (ne_of_lt below) ((congrArg Order.coheight hy.2.symm).trans eq)
  refine Exists.elim (full V hx D miss) fun y hy => ?_
  apply hy.2.2
  refine Exists.intro y (And.intro ?_ rfl)
  by_cases e : y = x
  next => exact Or.inl e
  next => exact Or.inr (And.intro hy.1 (And.intro hy.2.1 e))

/-- A fixed section family, zero at the common point, has the
identity evaluation matrix at n points of the exception. -/
def anchorTable (n : Nat) (s : Fin n -> LocalSection X O) : Prop :=
  (forall i, Point.evaluate O (s i) x = 0) /\
  Exists fun a : Fin n -> V =>
    (forall i, Membership.mem (exceptionSet X A U) (a i).val) /\
      forall i j, Point.evaluate O (s j) (a i).val = if j = i then 1 else 0

set_option maxHeartbeats 1600000 in
include inside full hx below in
/-- Every affine chart at a full germ admits arbitrary finite
interpolation tables built by multiplying pair separators. -/
theorem anchor_products (aff : IsAffineOpen O) (n : Nat) :
    Exists fun s : Fin n -> LocalSection X O => anchorTable X O V A U x n s := by
  let e := Set.Infinite.natEmbedding _ (many_rows X V A z U x full hx below)
  let a (i : Fin n) : V := Subtype.mk (e i.val).val (e i.val).property.1
  let b : V := Subtype.mk x hx
  have inj : Function.Injective a := by
    intro i j eq
    exact Fin.val_injective (e.injective (Subtype.ext (congrArg (fun y : V => y.val) eq)))
  have away (i : Fin n) : Not (a i = b) :=
    fun h => (e i.val).property.2.2 (congrArg Subtype.val h)
  refine Exists.elim (product_table X O V inside aff b n a inj away) fun s hs =>
    Exists.intro s (And.intro ?_ (Exists.intro a (And.intro (fun i =>
      (e i.val).property.2.1) ?_)))
  next =>
    intro i
    exact (rimEval_value X O V inside b (s i)).symm.trans (hs.1 i)
  next =>
    intro i j
    exact (rimEval_value X O V inside (a i) (s j)).symm.trans (hs.2 i j)

end
end LegendreTensor.Hodge
