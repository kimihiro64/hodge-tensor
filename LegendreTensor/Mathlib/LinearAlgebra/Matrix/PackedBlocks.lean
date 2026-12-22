/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.LayerBlocks

/-!
# Packing a common list of operator blocks

Split the copies of each type across a chosen positive number of rows.
Copy identifiers use different slots within a row. All rows run the
same joint operator on the short register and the external register.
The encoding and decoding act on the memory alone.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

variable {F Y W K J Z : Type} [Field F] [Fintype Y] [DecidableEq Y]
    [Fintype W] [DecidableEq W] [Fintype K] [Fintype J] [DecidableEq J]
    [Fintype Z] [DecidableEq Z] {P : J -> Type}
    [forall j, Fintype (P j)] [forall j, DecidableEq (P j)] {r : Nat}

/-- Fix just the input and output of the external register. -/
def piece (M : Matrix (Prod W Y) (Prod W Y) F) (w v : W) : Matrix Y Y F :=
  M.submatrix (Prod.mk w) (Prod.mk v)

/-- One joint operator G on the short register and the external register.
The row index travels unchanged. Both local maps are independent of the
external input and output. -/
def packed (r s : Nat) (M : Matrix (Prod W Y) (Prod W Y) F) : Prop :=
  _root_.Exists fun Z : Type => _root_.Exists fun f : Fintype Z =>
    letI := f
    _root_.Exists fun L : Matrix Y (Prod Z (Fin r)) F =>
    _root_.Exists fun U : Matrix (Prod Z (Fin r)) Y F =>
    _root_.Exists fun G : W -> W -> Matrix Z Z F =>
      Fintype.card Y <= r * Fintype.card Z /\
      r * Fintype.card Z <= Fintype.card Y + (r-1)*s /\
      L * U = 1 /\
      forall w v, piece M w v = L * kronecker (G w v) (1 : Matrix (Fin r) (Fin r) F) * U

private def copies (b : K -> J) (j : J) : Nat :=
  Fintype.card {k // b k = j}

private theorem count_copies (b : K -> J) (d : J -> Nat) :
    Finset.univ.sum (fun j => copies b j * d j) = Finset.univ.sum (fun k => d (b k)) := by
  rw [<- Fintype.sum_fiberwise b]
  apply Finset.sum_congr rfl
  intro j _
  have same (k : {k // b k = j}) : d (b k.val) = d j := congrArg d k.property
  simp only [same, Finset.sum_const, Finset.card_univ, smul_eq_mul, copies]

omit [Fintype J] in
private theorem slots {b : K -> J} (hr : 0 < r) :
    _root_.Exists fun n : J -> Nat =>
    _root_.Exists fun i : forall k, Fin (n (b k)) =>
    _root_.Exists fun row : K -> Fin r =>
      (forall j, copies b j <= r * n j /\ r * n j <= copies b j + (r-1)) /\
      Function.Injective (fun k =>
      (@Sigma.mk J (fun j => Fin (n j)) (b k) (i k), row k)) := by
  let n := fun j => (copies b j + (r-1)) / r
  have bounds (j : J) : copies b j <= r * n j /\ r * n j <= copies b j + (r-1) := by
    have e := Nat.div_add_mod (copies b j + (r-1)) r
    have h := Nat.mod_lt (copies b j + (r-1)) hr
    unfold n
    omega
  let pos := fun k => Fintype.equivFin {l // b l = b k} (Subtype.mk k rfl)
  let i := fun k => Fin.mk ((pos k).val / r) (by
    apply (Nat.div_lt_iff_lt_mul hr).mpr
    rw [Nat.mul_comm]
    exact lt_of_lt_of_le (pos k).isLt (bounds (b k)).1 : (pos k).val / r < n (b k))
  let row := fun k => Fin.mk ((pos k).val % r) (Nat.mod_lt _ hr)
  refine _root_.Exists.intro n (_root_.Exists.intro i (_root_.Exists.intro row
    (And.intro bounds ?_)))
  intro k l h
  have hs : @Sigma.mk J (fun j => Fin (n j)) (b k) (i k) =
      @Sigma.mk J (fun j => Fin (n j)) (b l) (i l) := congrArg Prod.fst h
  have jt : b k = b l := congrArg Sigma.fst hs
  have same : (pos k).val = (pos l).val := by
    have a : (pos k).val / r = (pos l).val / r :=
      congrArg (fun z : Sigma (fun j => Fin (n j)) => z.snd.val) hs
    have c : (pos k).val % r = (pos l).val % r :=
      congrArg (fun z => z.2.val) h
    have e := Nat.div_add_mod (pos k).val r
    rw [a, c] at e
    exact e.symm.trans (Nat.div_add_mod _ _)
  have inj (j : J) (x y : {k // b k = j})
      (e : (Fintype.equivFin _ x).val = (Fintype.equivFin _ y).val) : x.val = y.val :=
    congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext e))
  have e (j : J) (he : b k = j) :
      (Fintype.equivFin {x // b x = j} (Subtype.mk k he)).val = (pos k).val := by
    subst j
    rfl
  exact inj (b l) (Subtype.mk k jt) (Subtype.mk l rfl) ((e _ jt).trans same)

private def pick {A B : Type} [DecidableEq B] (f : A -> B) : Matrix A B F :=
  Matrix.of fun a b => if f a = b then 1 else 0

private theorem pick_entry {A B : Type} (f : A -> Z) (g : B -> Z) (M : Matrix Z Z F)
    (i : A) (j : B) :
    (pick (F := F) f * M * (pick (F := F) g).transpose) i j = M (f i) (g j) := by
  simp only [Matrix.mul_apply, pick, Matrix.of_apply, Matrix.transpose_apply, ite_mul, mul_ite,
    one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

section Layout
variable {H : Type} [Fintype H] [DecidableEq H] {Q : H -> Type}
  [forall h, Fintype (Q h)] [forall h, DecidableEq (Q h)]

private def loc (j : K -> H) (row : K -> Fin r) (k : K) :
    Matrix (Q (j k)) (Prod (Sigma Q) (Fin r)) F :=
  pick (fun a => (Sigma.mk (j k) a, row k))

omit [Fintype K] in
private theorem select_block (j : K -> H) (row : K -> Fin r)
    (D : forall h, Matrix (Q h) (Q h) F) (k : K) :
    loc (Q := Q) (F := F) j row k * kronecker (blockDiagonal' D) (1 : Matrix (Fin r) (Fin r) F) *
      (loc (Q := Q) (F := F) j row k).transpose = D (j k) := by
  ext i l
  unfold loc
  rw [pick_entry]
  simp [kronecker]

omit [Fintype K] in
private theorem miss_block (j : K -> H) (row : K -> Fin r)
    (inj : Function.Injective (fun k => (j k, row k)))
    (D : forall h, Matrix (Q h) (Q h) F) (k l : K) (ne : Not (k = l)) :
    loc (Q := Q) (F := F) j row k * kronecker (blockDiagonal' D) (1 : Matrix (Fin r) (Fin r) F) *
      (loc (Q := Q) (F := F) j row l).transpose = 0 := by
  ext i a
  unfold loc
  rw [pick_entry, Matrix.zero_apply]
  by_cases eq : j k = j l
  next =>
    have diff : Not (row k = row l) := fun e => ne (inj (Prod.ext eq e))
    simp [kronecker, diff]
  next =>
    simp only [kronecker, kroneckerMap_apply, blockDiagonal'_apply_ne D _ _ eq, zero_mul]

private def decode (j : K -> H) (row : K -> Fin r) (L : forall k, Matrix Y (Q (j k)) F) :=
  Finset.univ.sum fun k => L k * loc (Q := Q) (F := F) j row k

private def encode (j : K -> H) (row : K -> Fin r) (U : forall k, Matrix (Q (j k)) Y F) :=
  Finset.univ.sum fun k => (loc (Q := Q) (F := F) j row k).transpose * U k

private theorem recover (j : K -> H) (row : K -> Fin r)
    (inj : Function.Injective (fun k => (j k, row k)))
    (L : forall k, Matrix Y (Q (j k)) F) (U : forall k, Matrix (Q (j k)) Y F)
    (hs : splits L U) (D : forall h, Matrix (Q h) (Q h) F)
    (A : Matrix Y Y F) (h : forall k, A * L k = L k * D (j k)) :
    A = decode (Q := Q) j row L * kronecker (blockDiagonal' D) (1 : Matrix (Fin r) (Fin r) F) *
      encode (Q := Q) j row U := by
  calc
    A = A * Finset.univ.sum (fun k => L k * U k) := by rw [hs.1, Matrix.mul_one]
    _ = _ := by
      unfold encode decode
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_sum, Finset.sum_eq_single k]
      next =>
        rw [<- Matrix.mul_assoc A, h k,
          Matrix.mul_assoc (L k) (loc (Q := Q) (F := F) j row k),
          <- Matrix.mul_assoc _ _ (U k),
          Matrix.mul_assoc (L k) (loc (Q := Q) (F := F) j row k * _), select_block]
      next =>
        intro l _ ne
        rw [Matrix.mul_assoc (L k) (loc (Q := Q) (F := F) j row k), <- Matrix.mul_assoc _ _ (U l),
          Matrix.mul_assoc (L k), miss_block j row inj D k l (Ne.symm ne),
          Matrix.mul_zero, Matrix.zero_mul]
      next => simp

end Layout

private theorem width {b : K -> J} {a : Nat} {n : J -> Nat}
    (d : J -> Nat) (total : Finset.univ.sum (fun k => d (b k)) = a)
    (bound : forall j, copies b j <= r * n j /\ r * n j <= copies b j + (r-1)) :
    a <= r * Finset.univ.sum (fun j => n j * d j) /\
    r * Finset.univ.sum (fun j => n j * d j) <= a + (r-1) * Finset.univ.sum d := by
  rw [<- total, <- count_copies b d, Finset.mul_sum, Finset.mul_sum, <- Finset.sum_add_distrib]
  constructor
  next =>
    apply Finset.sum_le_sum
    intro j _
    rw [<- Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (bound j).1
  next =>
    apply Finset.sum_le_sum
    intro j _
    rw [<- Nat.mul_assoc, <- Nat.add_mul]
    exact Nat.mul_le_mul_right _ (bound j).2

omit [DecidableEq Y] in
private theorem piece_mul {Z : Type} [Fintype Z] (M : Matrix (Prod W Y) (Prod W Y) F)
    (D : Matrix (Prod W Z) (Prod W Z) F) (L : Matrix Y Z F)
    (h : M * kronecker (1 : Matrix W W F) L = kronecker (1 : Matrix W W F) L * D)
    (w v : W) : piece M w v * L = L * piece D w v := by
  ext i j
  have e := congrArg (fun A : Matrix (Prod W Y) (Prod W Z) F => A (w,i) (v,j)) h
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, kronecker, Matrix.one_apply, ite_mul,
    mul_ite, piece] using e

set_option maxHeartbeats 1200000 in
-- The block types and actual copy indices have different dependent dimensions.
theorem pack_listed [CharZero F]
    {B : forall j, Matrix (Prod W (P j)) (Prod W (P j)) F}
    {M : Matrix (Prod W Y) (Prod W Y) F} (h : listed P B M) (hr : 0 < r) :
    packed r (Finset.univ.sum fun j => Fintype.card (P j)) M := by
  refine _root_.Exists.elim h fun A ha => _root_.Exists.elim ha fun fa hb => ?_
  let _ : Fintype A := fa
  refine _root_.Exists.elim hb fun b hL => _root_.Exists.elim hL fun L hU => ?_
  refine _root_.Exists.elim hU fun U hs => ?_
  refine _root_.Exists.elim (slots (b := b) hr) fun n hn => ?_
  refine _root_.Exists.elim hn fun i hi => _root_.Exists.elim hi fun row info => ?_
  let H := Sigma (fun j => Fin (n j))
  let Q := fun h : H => P h.1
  let slot : A -> H := fun k => Sigma.mk (b k) (i k)
  let G := fun w v : W => blockDiagonal' (fun j : H => piece (B j.1) w v)
  have card : Fintype.card (Sigma Q) =
      Finset.univ.sum (fun j => n j * Fintype.card (P j)) := by
    rw [Fintype.card_sigma, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    change Finset.univ.sum (fun _ : Fin (n j) => Fintype.card (P j)) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have size := width (fun j => Fintype.card (P j)) (splits_card hs.1) info.1
  rw [<- card] at size
  refine _root_.Exists.intro (Sigma Q) (_root_.Exists.intro (inferInstance : Fintype (Sigma Q))
    (_root_.Exists.intro (decode (Q := Q) slot row L) (_root_.Exists.intro
      (encode (Q := Q) slot row U) (_root_.Exists.intro G (And.intro size.1
        (And.intro size.2 (And.intro ?_ ?_)))))))
  next =>
    have e := recover (Q := Q) slot row info.2 L U hs.1 (fun _ => 1) 1
      (by intro k; rw [Matrix.one_mul, Matrix.mul_one])
    have one : blockDiagonal' (fun j => (1 : Matrix (Q j) (Q j) F)) = 1 :=
      blockDiagonal'_one
    rw [one] at e
    unfold kronecker at e
    rw [one_kronecker_one, Matrix.mul_one] at e
    exact e.symm
  next =>
    intro w v
    exact recover (Q := Q) slot row info.2 L U hs.1 (fun j => piece (B j.1) w v)
      (piece M w v) (fun k => piece_mul M _ (L k) (hs.2 k) w v)

/-- Choose a single row count from the ambient and listed dimensions.
It works for every packing obeying the padding bound, independently of
the multiplicities. The overhead fraction is strictly below 1/h. -/
theorem row_budget {a s h : Nat} (ha : 0 < a) (hs : 0 < s) (hh : 0 < h) :
    _root_.Exists fun r : Nat => 0 < r /\
      forall w : Nat, r*w <= a + (r-1)*s ->
        w < (h+1)*s /\ h*(r*w) < (h+1)*a := by
  let k := (a-1) / (h*s)
  have pos := Nat.mul_pos hh hs
  have lo : k * (h*s) < a := by
    rw [Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.mul_div_le _ _) (by omega)
  have hi : a <= (k+1)*(h*s) := by
    have e : (a-1)/(h*s) < k+1 := Nat.lt_succ_self k
    have f := (Nat.div_lt_iff_lt_mul pos).mp e
    omega
  refine _root_.Exists.intro (k+1) (And.intro (Nat.succ_pos k) ?_)
  intro w bound
  rw [Nat.add_sub_cancel] at bound
  constructor
  next =>
    by_contra! heavy
    have e := Nat.mul_le_mul_left (k+1) heavy
    nlinarith only [hi, bound, hs, e]
  next =>
    have e := Nat.mul_le_mul_left h bound
    nlinarith only [lo, e]

end
end Matrix.Joint
