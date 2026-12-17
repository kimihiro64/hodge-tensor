/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Matrix rank under block sums and Kronecker products

A matrix over a field factors through an identity matrix of the same rank.
The identity in turn factors through the matrix. Both constructions respect
block sums and Kronecker products, including rectangular and empty matrices.
-/

set_option autoImplicit false

noncomputable section

namespace Matrix

universe u v u' v' w

variable {F : Type w} [Field F] {m : Type u} {n : Type v} {p : Type u'} {q : Type v'}

/-- A two-sided linear image, with the smaller matrix written first. -/
def FactorsThrough [Fintype p] [Fintype q] (A : Matrix m n F) (B : Matrix p q F) : Prop :=
  Exists fun L : Matrix m p F => Exists fun R : Matrix q n F => A = L * B * R

/-- Multiplication on the two sides never raises rank. -/
theorem FactorsThrough.rank_le [Fintype n] [Fintype p] [Fintype q]
    {A : Matrix m n F} {B : Matrix p q F} (h : A.FactorsThrough B) : A.rank <= B.rank := by
  rw [h.choose_spec.choose_spec]
  exact le_trans (rank_mul_le_left _ _) (rank_mul_le_right _ _)

/-- Rank-sized identity matrix and two factorizations, one in each direction. -/
theorem factorsThrough_rank_identity [Fintype m] [Fintype n] (A : Matrix m n F) :
    And (A.FactorsThrough (1 : Matrix (Fin A.rank) (Fin A.rank) F))
      (FactorsThrough (1 : Matrix (Fin A.rank) (Fin A.rank) F) A) := by
  classical
  let f := A.mulVecLin
  let e := (Module.finBasis F (LinearMap.range f)).equivFun
  let g := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let h := e.toLinearMap.comp f.rangeRestrict
  have gh : g.comp h = f := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (f.rangeRestrict x))).val = f x
    rw [e.symm_apply_apply]
    rfl
  have l := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    ((LinearMap.range f).subtype_injective.comp e.symm.injective))
  have r := h.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (e.surjective.comp (LinearMap.range_eq_top.mp f.range_rangeRestrict)))
  have ha : A = g.toMatrix' * h.toMatrix' := by
    rw [<- LinearMap.toMatrix'_comp, gh]
    exact (LinearMap.toMatrix'.apply_symm_apply A).symm
  refine And.intro (Exists.intro g.toMatrix' (Exists.intro h.toMatrix' ?_))
    (Exists.intro l.choose.toMatrix' (Exists.intro r.choose.toMatrix' ?_))
  case refine_1 =>
    exact ha.trans (congrArg (fun x => x * h.toMatrix') (Matrix.mul_one g.toMatrix').symm)
  case refine_2 =>
    change (1 : Matrix (Fin (Module.finrank F f.range)) _ F) =
      l.choose.toMatrix' * A * r.choose.toMatrix'
    rw [ha, <- Matrix.mul_assoc, Matrix.mul_assoc _ h.toMatrix',
      <- LinearMap.toMatrix'_comp, <- LinearMap.toMatrix'_comp, l.choose_spec,
      r.choose_spec, LinearMap.toMatrix'_id, Matrix.one_mul]

section Operations

variable {a b c d : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    {A : Matrix m n F} {B : Matrix p q F} {U : Matrix a b F} {V : Matrix c d F}

/-- Independent two-sided images can be applied to the two diagonal blocks. -/
theorem FactorsThrough.blocks (h : A.FactorsThrough U) (k : B.FactorsThrough V) :
    (fromBlocks A 0 0 B).FactorsThrough (fromBlocks U 0 0 V) := by
  refine Exists.intro (fromBlocks h.choose 0 0 k.choose)
    (Exists.intro (fromBlocks h.choose_spec.choose 0 0 k.choose_spec.choose) ?_)
  conv =>
    lhs
    rw [h.choose_spec.choose_spec, k.choose_spec.choose_spec]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

/-- Independent two-sided images can be applied to the product alphabet. -/
theorem FactorsThrough.kron (h : A.FactorsThrough U) (k : B.FactorsThrough V) :
    (kronecker A B).FactorsThrough (kronecker U V) := by
  refine Exists.intro (kronecker h.choose k.choose)
    (Exists.intro (kronecker h.choose_spec.choose k.choose_spec.choose) ?_)
  conv =>
    lhs
    rw [h.choose_spec.choose_spec, k.choose_spec.choose_spec]
  unfold kronecker
  rw [mul_kronecker_mul, mul_kronecker_mul]

end Operations

variable [Finite m] [Fintype n] [Finite p] [Fintype q]

/-- The rank of a block diagonal sum is the sum of the two ranks. -/
theorem rank_fromBlocks_zero_zero (A : Matrix m n F) (B : Matrix p q F) :
    (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite p
  have h := A.factorsThrough_rank_identity
  have k := B.factorsThrough_rank_identity
  have eq := le_antisymm (h.1.blocks k.1).rank_le (h.2.blocks k.2).rank_le
  rwa [fromBlocks_one, Matrix.rank_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at eq

/-- Matrix rank over a field is multiplicative under Kronecker products. -/
theorem rank_kronecker (A : Matrix m n F) (B : Matrix p q F) :
    (kronecker A B).rank = A.rank * B.rank := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite p
  have h := A.factorsThrough_rank_identity
  have k := B.factorsThrough_rank_identity
  have eq := le_antisymm (h.1.kron k.1).rank_le (h.2.kron k.2).rank_le
  unfold kronecker at eq
  rw [one_kronecker_one, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at eq
  exact eq

end Matrix

end
