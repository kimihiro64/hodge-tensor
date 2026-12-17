/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.RankProduct
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Diagonal
import Mathlib.Basic.NNReal.Defs
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Spectral points from cuts of a set of tensor sites

For any cut with a site on each side, ordinary matrix rank gives a
monotone semiring homomorphism on mutual restriction classes. We group
the entire alphabet on each side, including mixed tags in direct sums.
This implements the flattening example of Section 3 in OpenAI,
Arithmetic tensor geometry (December 11, 2026).
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {S : Type u} {X Y : S -> Type v} {F : Type w}

/-- Joint assignments to the sites on one side of a cut. -/
abbrev Side (p : S -> Prop) (X : S -> Type v) := (s : Subtype p) -> X s.val

open Classical in
/-- The flattening with rows on the true side and columns on the false side. -/
def flatten (p : S -> Prop) (T : Tensor F X) :
    Matrix (Side p X) (Side (fun s => Not (p s)) X) F :=
  Matrix.of fun i j => T ((Equiv.piEquivPiSubtypeProd p X).symm (i, j))

open Classical in
/-- Splitting a joint assignment recovers the corresponding matrix entry. -/
theorem flatten_split (p : S -> Prop) (T : Tensor F X) (x : (s : S) -> X s) :
    flatten p T (fun i => x i.val) (fun j => x j.val) = T x :=
  congrArg T ((Equiv.piEquivPiSubtypeProd p X).symm_apply_apply x)

private theorem flatten_ext (p : S -> Prop) (T : Tensor F X)
    (M : Matrix (Side p X) (Side (fun s => Not (p s)) X) F)
    (h : forall x : (s : S) -> X s, M (fun i => x i.val) (fun j => x j.val) = T x) :
    flatten p T = M := by
  apply Matrix.ext
  intro i j
  classical
  let e := Equiv.piEquivPiSubtypeProd p X
  have ht (x) : M (e x).1 (e x).2 = T x := h x
  have k := ht (e.symm (i, j))
  rw [e.apply_symm_apply] at k
  exact k.symm

variable [Field F] [Fintype S]

open Classical in
/-- The matrix acting on all coordinates of one side simultaneously. -/
def sideMap (p : S -> Prop) (f : LocalMap F X Y) : Matrix (Side p Y) (Side p X) F :=
  Matrix.of fun y x => Finset.univ.prod fun i : Subtype p => f i.val (y i) (x i)

/-- The product of the side coefficients is the full kernel. -/
theorem sideMap_mul (p : S -> Prop) (f : LocalMap F X Y)
    (y : (s : S) -> Y s) (x : (s : S) -> X s) :
    sideMap p f (fun i => y i.val) (fun i => x i.val) *
      sideMap (fun s => Not (p s)) f (fun j => y j.val) (fun j => x j.val) =
        kernel f y x :=
  by
    classical
    unfold kernel sideMap
    simp only [Matrix.of_apply]
    convert Fintype.prod_subtype_mul_prod_subtype p (fun s => f s (y s) (x s)) using 1
    congr 4
    apply Subsingleton.elim

variable [forall s, Fintype (X s)]

open Classical in
/-- Grouping local restrictions gives one matrix on each side of the cut. -/
theorem flatten_act (p : S -> Prop) (f : LocalMap F X Y) (T : Tensor F X) :
    flatten p (act f T) =
      sideMap p f * flatten p T * (sideMap (fun s => Not (p s)) f).transpose := by
  apply flatten_ext
  intro y
  let e := Equiv.piEquivPiSubtypeProd p X
  let L := sideMap p f (fun i => y i.val)
  let R := sideMap (fun s => Not (p s)) f (fun j => y j.val)
  symm
  unfold act
  refine (Fintype.sum_equiv e _ (fun z => L z.1 * flatten p T z.1 z.2 * R z.2) ?_).trans ?_
  case refine_1 =>
    intro x
    have hk : L (e x).1 * R (e x).2 = kernel f y x := sideMap_mul p f y x
    have ht : flatten p T (e x).1 (e x).2 = T x := flatten_split p T x
    rw [<- hk, ht, mul_right_comm]
  case refine_2 =>
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply, L, R]

variable [forall s, Fintype (Y s)]

open Classical in
/-- Cut rank is monotone for tensor restriction. -/
theorem Restricts.flatten_rank (p : S -> Prop) {U : Tensor F Y} {T : Tensor F X}
    (h : Restricts U T) : (flatten p U).rank <= (flatten p T).rank := by
  have k : Matrix.FactorsThrough (flatten p U) (flatten p T) := by
    refine Exists.intro (sideMap p h.choose)
      (Exists.intro (sideMap (fun s => Not (p s)) h.choose).transpose ?_)
    exact (congrArg (flatten p) h.choose_spec.symm).trans (flatten_act p h.choose T)
  exact k.rank_le

open Classical in
/-- Pairing the labels at each site reindexes a Kronecker product. -/
theorem flatten_tensor_rank (p : S -> Prop) (T : Tensor F X) (U : Tensor F Y) :
    (flatten p (tensor T U)).rank = (flatten p T).rank * (flatten p U).rank := by
  let pair (r : S -> Prop) := Equiv.arrowProdEquivProdArrow (Subtype r)
    (fun i => X i.val) (fun i => Y i.val)
  let K := Matrix.kronecker (flatten p T) (flatten p U)
  have he : flatten p (tensor T U) = K.submatrix (pair p) (pair (fun s => Not (p s))) := by
    apply flatten_ext
    intro z
    exact congr (congrArg (fun a b => a * b) (flatten_split p T (fun s => (z s).1)))
      (flatten_split p U (fun s => (z s).2))
  rw [he, Matrix.rank_submatrix]
  exact Matrix.rank_kronecker _ _

section Tags

private def tag (p : S -> Prop) :
    Sum (Side p X) (Side p Y) -> Side p (fun s => Sum (X s) (Y s)) :=
  Sum.elim (fun x i => Sum.inl (x i)) (fun y i => Sum.inr (y i))

omit [Field F] [Fintype S] [forall s, Fintype (X s)] [forall s, Fintype (Y s)] in
private theorem tag_inj (p : S -> Prop) (h : Nonempty (Subtype p)) :
    Function.Injective (tag (X := X) (Y := Y) p) := by
  intro x y e
  cases x <;> cases y
  case inl.inl =>
    exact congrArg Sum.inl (funext fun i => Sum.inl.inj (congrFun e i))
  case inr.inr =>
    exact congrArg Sum.inr (funext fun i => Sum.inr.inj (congrFun e i))
  case inl.inr =>
    have k := congrFun e (Classical.choice h)
    cases k
  case inr.inl =>
    have k := congrFun e (Classical.choice h)
    cases k

private def tagColumns (p : S -> Prop) (F : Type w) [Field F] (X Y : S -> Type v) :
    Matrix (Side p (fun s => Sum (X s) (Y s))) (Sum (Side p X) (Side p Y)) F :=
  Matrix.fromCols (sideMap p (send F (fun _ => Sum.inl))) (sideMap p (send F (fun _ => Sum.inr)))

open Classical in
omit [forall s, Fintype (X s)] [forall s, Fintype (Y s)] in
private theorem tagColumns_apply (p : S -> Prop)
    (i : Side p (fun s => Sum (X s) (Y s))) (j : Sum (Side p X) (Side p Y)) :
    tagColumns p F X Y i j = if tag p j = i then 1 else 0 := by
  cases j with
  | inl x =>
    convert kernelSend F (X := fun s : Subtype p => X s.val)
      (Y := fun s => Sum (X s.val) (Y s.val)) (fun _ => Sum.inl) x i using 1
    case e'_2 => rfl
    case e'_3 => split <;> split <;> first | rfl | contradiction
  | inr y =>
    convert kernelSend F (X := fun s : Subtype p => Y s.val)
      (Y := fun s => Sum (X s.val) (Y s.val)) (fun _ => Sum.inr) y i using 1
    case e'_2 => rfl
    case e'_3 => split <;> split <;> first | rfl | contradiction

omit [forall s, Fintype (X s)] [forall s, Fintype (Y s)] in
private theorem tagColumns_left (p : S -> Prop) (h : Nonempty (Subtype p))
    [Fintype (Side p (fun s => Sum (X s) (Y s)))] [DecidableEq (Sum (Side p X) (Side p Y))] :
    (tagColumns p F X Y).transpose * tagColumns p F X Y = 1 := by
  classical
  apply Matrix.ext
  intro i j
  have hi := tag_inj (X := X) (Y := Y) p h
  simp [Matrix.mul_apply, Matrix.transpose_apply, tagColumns_apply,
    hi.eq_iff, Matrix.one_apply, eq_comm]

open Classical in
private theorem flatten_direct (p : S -> Prop) (T : Tensor F X) (U : Tensor F Y) :
    flatten p (direct T U) =
      tagColumns p F X Y * Matrix.fromBlocks (flatten p T) 0 0 (flatten p U) *
        (tagColumns (fun s => Not (p s)) F X Y).transpose := by
  have add (A B : Tensor F (fun s => Sum (X s) (Y s))) :
      flatten p (A + B) = flatten p A + flatten p B := rfl
  unfold direct push tagColumns
  rw [add, flatten_act, flatten_act, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
    Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add, Matrix.fromCols_mul_fromRows]

open Classical in
/-- Separate tags on each side of the cut give exact additivity on direct sums.
    Both sides must have a site so the common tags can be read back. -/
theorem flatten_direct_rank (p : S -> Prop) (hl : Nonempty (Subtype p))
    (hr : Nonempty (Subtype (fun s => Not (p s)))) (T : Tensor F X) (U : Tensor F Y) :
    (flatten p (direct T U)).rank = (flatten p T).rank + (flatten p U).rank := by
  let B := Matrix.fromBlocks (flatten p T) 0 0 (flatten p U)
  let L := tagColumns p F X Y
  let R := tagColumns (fun s => Not (p s)) F X Y
  have up : Matrix.FactorsThrough (flatten p (direct T U)) B :=
    Exists.intro L (Exists.intro R.transpose (flatten_direct p T U))
  have down : Matrix.FactorsThrough B (flatten p (direct T U)) := by
    have hL : L.transpose * L = 1 := tagColumns_left (X := X) (Y := Y) (F := F) p hl
    have hR : R.transpose * R = 1 :=
      tagColumns_left (X := X) (Y := Y) (F := F) (fun s => Not (p s)) hr
    refine Exists.intro L.transpose (Exists.intro R ?_)
    have e : flatten p (direct T U) = L * B * R.transpose := flatten_direct p T U
    rw [e, <- Matrix.mul_assoc, <- Matrix.mul_assoc, hL, Matrix.one_mul, Matrix.mul_assoc,
      hR, Matrix.mul_one]
  exact (le_antisymm up.rank_le down.rank_le).trans (Matrix.rank_fromBlocks_zero_zero _ _)

end Tags

namespace Classes

open Classical in
/-- The matrix rank across a specified partition, independent of presentation. -/
def cutRank (p : S -> Prop) : Classes.{u, v, w} S F -> Nat :=
  Quotient.lift (fun A => (flatten p A.coeff).rank)
    (fun _ _ h => le_antisymm (h.1.flatten_rank p) (h.2.flatten_rank p))

open Classical in
/-- The value on an actual presentation. -/
theorem cutRank_ofRep (p : S -> Prop) (A : Presentation.{u, v, w} S F) :
    cutRank p (ofRep A) = (flatten p A.coeff).rank := rfl

/-- Cut rank is monotone on the quotient. -/
theorem cutRank_mono (p : S -> Prop) :
    Monotone (cutRank.{u, v, w} (F := F) p) := by
  intro a b
  refine induction a ?_
  intro A
  refine induction b ?_
  intro B
  rw [ofRep_le, cutRank_ofRep, cutRank_ofRep]
  exact fun h => h.flatten_rank p

private theorem cutRank_unit (p : S -> Prop) :
    cutRank p (1 : Classes.{u, v, w} S F) = 1 := by
  classical
  let L := Side p (fun _ => PUnit.{v+1})
  let R := Side (fun s => Not (p s)) (fun _ => PUnit.{v+1})
  let e : Equiv R L := Equiv.ofUnique _ _
  let T : Tensor F (fun _ : S => PUnit.{v+1}) := fun _ => 1
  have he : flatten p T = (1 : Matrix L L F).submatrix (Equiv.refl L) e := by
    apply Matrix.ext
    intro i j
    change (1 : F) = (1 : Matrix L L F) i (e j)
    rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _)]
  change (flatten p T).rank = 1
  rw [he, Matrix.rank_submatrix, Matrix.rank_one, Fintype.card_unique]

/-- A nontrivial cut supplies a unital semiring homomorphism to the
    nonnegative reals. Its monotonicity is proved by cutPoint_mono. -/
def cutPoint (p : S -> Prop) (hl : Nonempty (Subtype p))
    (hr : Nonempty (Subtype (fun s => Not (p s)))) :
    RingHom (Classes.{u, v, w} S F) NNReal where
  toFun a := (cutRank p a : NNReal)
  map_zero' := by
    classical
    change ((flatten p (Presentation.empty.{u, v, w} S F).coeff).rank : NNReal) = 0
    have he : flatten p (Presentation.empty.{u, v, w} S F).coeff = 0 := rfl
    rw [he, Matrix.rank_zero, Nat.cast_zero]
  map_one' := by rw [cutRank_unit, Nat.cast_one]
  map_add' := by
    intro a b
    refine induction a ?_
    intro A
    refine induction b ?_
    intro B
    rw [ofRep_add, cutRank_ofRep, cutRank_ofRep, cutRank_ofRep, <- Nat.cast_add]
    exact congrArg (fun n : Nat => (n : NNReal)) (flatten_direct_rank p hl hr A.coeff B.coeff)
  map_mul' := by
    intro a b
    refine induction a ?_
    intro A
    refine induction b ?_
    intro B
    rw [ofRep_mul, cutRank_ofRep, cutRank_ofRep, cutRank_ofRep, <- Nat.cast_mul]
    exact congrArg (fun n : Nat => (n : NNReal)) (flatten_tensor_rank p A.coeff B.coeff)

/-- The cut functional is an ordinary spectral point. -/
theorem cutPoint_mono (p : S -> Prop) (hl : Nonempty (Subtype p))
    (hr : Nonempty (Subtype (fun s => Not (p s)))) :
    Monotone (cutPoint.{u, v, w} (F := F) p hl hr) :=
  fun _ _ h => Nat.cast_le.mpr (cutRank_mono p h)

/-- For a nonempty finite site type, unrestricted spectral feasibility over
    a field is equivalent to the presence of at least two distinct sites. -/
theorem exists_point_iff_nontrivial [Nonempty S] :
    (Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal => Monotone f) <->
      Nontrivial S := by
  constructor
  case mp =>
    intro e
    apply Classical.byContradiction
    intro hn
    let u : Subsingleton S := not_nontrivial_iff_subsingleton.mp hn
    let : Unique S := { default := Classical.arbitrary S, uniq := fun _ => u.elim _ _ }
    have h : Not ((1 : NNReal) + 1 <= 1) := (lt_add_of_pos_right _ zero_lt_one).not_ge
    exact no_point_of_unique h e.choose e.choose_spec
  case mpr =>
    intro h
    have w := h.exists_pair_ne
    let p := fun s => s = w.choose
    have hl : Nonempty (Subtype p) := Nonempty.intro (Subtype.mk w.choose rfl)
    have hr : Nonempty (Subtype (fun s => Not (p s))) :=
      Nonempty.intro (Subtype.mk w.choose_spec.choose w.choose_spec.choose_spec.symm)
    exact Exists.intro (cutPoint p hl hr) (cutPoint_mono p hl hr)

end Classes

end TensorGeometry

end
