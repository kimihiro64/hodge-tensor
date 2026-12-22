/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.CellSplitting

/-!
# One list of blocks for a product of layers

The external register is arbitrary. A block type specifies a template
at each cell, independently of the copy selected at that cell.
Every layer and the entire product respect the same inclusions.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

variable {F J W Y : Type} [Field F] [Fintype W] [DecidableEq W]
  [Fintype Y] [DecidableEq Y]

/-- A common list of blocks on an auxiliary memory and an external
register. Only the memory coordinates are split. The type of a copy
determines its whole operator, including the external register. -/
def listed (P : J -> Type) [forall j, Fintype (P j)] [forall j, DecidableEq (P j)]
    (D : forall j, Matrix (Prod W (P j)) (Prod W (P j)) F)
    (M : Matrix (Prod W Y) (Prod W Y) F) : Prop :=
  _root_.Exists fun K : Type => _root_.Exists fun fk : Fintype K =>
    letI := fk
    _root_.Exists fun b : K -> J =>
    _root_.Exists fun L : forall k, Matrix Y (P (b k)) F =>
    _root_.Exists fun U : forall k, Matrix (P (b k)) Y F =>
      splits L U /\ forall k,
        M * kronecker (1 : Matrix W W F) (L k) =
          kronecker (1 : Matrix W W F) (L k) * D (b k)

variable {C I V D : Type} [Fintype C] [DecidableEq C] [Fintype D] {d : J -> Nat} {m : Nat}

/-- Memory basis of one type tuple, with no external dimension included. -/
abbrev TupleSpace (d : J -> Nat) (b : C -> J) := (c : C) -> Fin (d (b c))

/-- Total dimension of the list before repeating types or dropping
unused ones. All choices, including types with no copies, are counted. -/
theorem tuple_card [Fintype J] (d : J -> Nat) :
    Finset.univ.sum (fun b : C -> J => Fintype.card (TupleSpace d b)) =
      (Finset.univ.sum d) ^ Fintype.card C := by
  simp only [TupleSpace, Fintype.card_pi, Fintype.card_fin]
  simpa only [Finset.prod_const, Finset.card_univ] using
    (Fintype.prod_sum (fun (_ : C) (j : J) => d j)).symm

/-- Evaluate one layer on a fixed tuple of template types. -/
def tupleLayer (T : Templates F I d) (w : D -> C -> Option I) (R : D -> Matrix W W F)
    (b : C -> J) : Matrix (Prod W (TupleSpace d b)) (Prod W (TupleSpace d b)) F :=
  Finset.univ.sum fun k => kronecker (R k) (parallelMap fun c =>
    (w k c).elim 1 (entryMatrix T (b c)))

/-- One operator per tuple for the full ordered product. -/
def tupleProduct (T : Templates F I d) (w : V -> D -> C -> Option I)
    (R : V -> D -> Matrix W W F) (vs : List V) (b : C -> J) :=
  (vs.map fun v => tupleLayer T (w v) (R v) b).prod

private theorem layer_restrict (T : Templates F I d) (w : D -> C -> Option I)
    (R : D -> Matrix W W F) (A : C -> I -> Matrix (Fin m) (Fin m) F)
    (b : C -> J) (L : forall c, Matrix (Fin m) (Fin (d (b c))) F)
    (h : forall c i, A c i * L c = L c * entryMatrix T (b c) i) :
    layer w R A * kronecker (1 : Matrix W W F) (parallelMap L) =
      kronecker (1 : Matrix W W F) (parallelMap L) * tupleLayer T w R b := by
  unfold layer tupleLayer
  rw [Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold kronecker
  rw [<- mul_kronecker_mul, <- mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, parallelMap_mul, parallelMap_mul]
  congr 2
  funext c
  cases w k c with
  | none => simp
  | some i => exact h c i

private theorem product_restrict (T : Templates F I d) (w : V -> D -> C -> Option I)
    (R : V -> D -> Matrix W W F) (vs : List V) (A : C -> I -> Matrix (Fin m) (Fin m) F)
    (b : C -> J) (L : forall c, Matrix (Fin m) (Fin (d (b c))) F)
    (h : forall c i, A c i * L c = L c * entryMatrix T (b c) i) :
    (vs.map fun v => layer (w v) (R v) A).prod *
        kronecker (1 : Matrix W W F) (parallelMap L) =
      kronecker (1 : Matrix W W F) (parallelMap L) * tupleProduct T w R vs b := by
  unfold tupleProduct
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, <- Matrix.mul_assoc,
      layer_restrict T (w v) (R v) A b L h, Matrix.mul_assoc, List.map_cons, List.prod_cons]

set_option maxHeartbeats 950000 in
-- Each cell and each selected type can have a different number of basis vectors.
theorem product_listed (T : Templates F I d) (w : V -> D -> C -> Option I)
    (R : V -> D -> Matrix W W F) (vs : List V) (A : C -> I -> Matrix (Fin m) (Fin m) F)
    {S : C -> Selection J} (h : forall c, approximant T 0 (S c) (A c)) :
    listed (TupleSpace (C := C) d) (tupleProduct T w R vs)
      (vs.map fun v => layer (w v) (R v) A).prod := by
  choose n b L U data using fun c => exact_splits (h c)
  let K := (c : C) -> Fin (n c)
  let pick := fun k : K => fun c => b c (k c)
  refine _root_.Exists.intro K (_root_.Exists.intro (inferInstance : Fintype K)
    (_root_.Exists.intro pick (_root_.Exists.intro
      (fun k => parallelMap fun c => L c (k c))
      (_root_.Exists.intro (fun k => parallelMap fun c => U c (k c)) (And.intro ?_ ?_)))))
  next => exact parallel_splits L U (fun c => (data c).2.1)
  next =>
    intro k
    exact product_restrict T w R vs A (pick k) (fun c => L c (k c))
      (fun c i => (data c).2.2 (k c) i)

section Controls
variable {X : Type} [Fintype X] [DecidableEq X] {Z Z' : Type}

private def colAt (x : X) (L : Matrix Y Z F) : Matrix (Prod Y X) Z F :=
  Matrix.of fun p j => if x = p.2 then L p.1 j else 0

private def rowAt (x : X) (U : Matrix Z Y F) : Matrix Z (Prod Y X) F :=
  Matrix.of fun j p => if x = p.2 then U j p.1 else 0

omit [DecidableEq Y] in
private theorem pairAt (x y : X) (U : Matrix Z Y F) (L : Matrix Y Z' F) :
    rowAt x U * colAt y L = if y = x then U * L else 0 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases e : y = x
  next => subst y; simp [rowAt, colAt, ite_mul, mul_ite, Matrix.mul_apply]
  next => simp [rowAt, colAt, ite_mul, mul_ite, e, Ne.symm e]

private theorem resolveAt {K : X -> Type} [forall x, Fintype (K x)]
    {Q : forall x, K x -> Type}
    [forall x i, Fintype (Q x i)] [forall x i, DecidableEq (Q x i)]
    (L : forall x i, Matrix Y (Q x i) F) (U : forall x i, Matrix (Q x i) Y F)
    (h : forall x, splits (L x) (U x)) :
    splits (P := fun k : Sigma K => Q k.1 k.2)
      (fun k => colAt k.1 (L k.1 k.2)) (fun k => rowAt k.1 (U k.1 k.2)) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  next =>
    rw [Fintype.sum_sigma]
    ext a b
    have atX (x : X) :
        (Finset.univ.sum (fun i => colAt x (L x i) * rowAt x (U x i))) a b =
        if x = a.2 then (if x = b.2 then (1 : Matrix Y Y F) a.1 b.1 else 0) else 0 := by
      rw [<- (h x).1]
      by_cases e : x = a.2 <;> by_cases f : x = b.2 <;>
        simp [Matrix.sum_apply, Matrix.mul_apply, colAt, rowAt, e, f]
    rw [Matrix.sum_apply]
    simp only [atX, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [Matrix.one_apply, Prod.ext_iff, <- ite_and, and_comm]
  next =>
    intro k
    rw [pairAt, ite_eq_left rfl, (h k.1).2.1]
  next =>
    intro k j ne
    cases k
    cases j
    rename_i x i y j
    change rowAt x (U x i) * colAt y (L y j) = 0
    rw [pairAt]
    by_cases e : y = x
    next =>
      subst y
      exact (ite_eq_left rfl).trans ((h x).2.2 i j (by rintro rfl; contradiction))
    next => exact ite_eq_right e

/-- Associate the two memory indices together, preserving the order
of the external, local memory and control coordinates. -/
def regroup (A : Matrix (Prod (Prod W Y) X) (Prod (Prod W Y) X) F) :
    Matrix (Prod W (Prod Y X)) (Prod W (Prod Y X)) F :=
  A.submatrix (fun i => ((i.1,i.2.1),i.2.2)) (fun i => ((i.1,i.2.1),i.2.2))

omit [DecidableEq Y] in
private theorem control_restrict [Fintype Z] (x : X)
    (A : X -> Matrix (Prod W Y) (Prod W Y) F) (B : Matrix (Prod W Z) (Prod W Z) F)
    (L : Matrix Y Z F)
    (eq : A x * kronecker (1 : Matrix W W F) L = kronecker (1 : Matrix W W F) L * B) :
    regroup (blockDiagonal A) * kronecker (1 : Matrix W W F) (colAt x L) =
      kronecker (1 : Matrix W W F) (colAt x L) * B := by
  ext p q
  have he := congrArg (fun M : Matrix (Prod W Y) (Prod W Z) F => M (p.1,p.2.1) q) eq
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker, kroneckerMap_apply] at he
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases e : x = p.2.2
  next =>
    subst x
    simpa only [regroup, submatrix_apply, blockDiagonal_apply, kronecker, kroneckerMap_apply,
      colAt, Matrix.of_apply, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Matrix.mul_apply, Fintype.sum_prod_type] using he
  next =>
    simp [regroup, blockDiagonal_apply, kronecker, colAt, ite_mul, mul_ite, e,
      Ne.symm e, Matrix.mul_apply, Fintype.sum_prod_type]

set_option maxHeartbeats 850000 in
-- The copy index is a dependent sum, even when the list of types is fixed.
theorem block_listed {P : J -> Type} [forall j, Fintype (P j)] [forall j, DecidableEq (P j)]
    (B : forall j, Matrix (Prod W (P j)) (Prod W (P j)) F)
    (A : X -> Matrix (Prod W Y) (Prod W Y) F) (h : forall x, listed P B (A x)) :
    listed P B (regroup (blockDiagonal A)) := by
  choose K fk b L U data using h
  let _ : forall x, Fintype (K x) := fk
  refine _root_.Exists.intro (Sigma K) (_root_.Exists.intro (inferInstance : Fintype (Sigma K))
    (_root_.Exists.intro (fun k => b k.1 k.2) (_root_.Exists.intro
      (fun k => colAt k.1 (L k.1 k.2))
      (_root_.Exists.intro (fun k => rowAt k.1 (U k.1 k.2)) (And.intro ?_ ?_)))))
  next => exact resolveAt L U (fun x => (data x).1)
  next => exact fun k => control_restrict k.1 A _ _ ((data k.1).2 k.2)

end Controls

end
end Matrix.Joint
