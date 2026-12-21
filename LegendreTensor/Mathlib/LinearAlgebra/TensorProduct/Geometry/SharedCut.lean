/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.TwoErrorRank
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SharedProduct

/-!
# Rank of a product of shared indices with two errors

Construct the identity blocks of OpenAI, Arithmetic tensor geometry
(11 December 2026), Section 2, directly from independent symbols and
their sets of readers. Retain all inconsistent row and column assignments
as zeros. Apply the improved minor estimate to the actual flattening.
-/

set_option autoImplicit false

noncomputable section

namespace Matrix

/-- Each pair of internal assignments gives an identity block on the
crossing assignment. Off the represented rows or columns all entries vanish. -/
structure IdentityGrid {m n : Type*} (A : Matrix m n Real) (L R K : Type*) where
  /-- Row address from the left internal and crossing assignments. -/
  row : L -> K -> m
  /-- Column address from the right internal and crossing assignments. -/
  col : R -> K -> n
  /-- A row determines both of its labels. -/
  injRow : forall l i a j, row l i = row a j -> And (l = a) (i = j)
  /-- A column determines both of its labels. -/
  injCol : forall r i b j, col r i = col b j -> And (r = b) (i = j)
  /-- Matching crossing assignments give a unit entry. -/
  unit : forall l r i, A (row l i) (col r i) = 1
  /-- Every nonzero entry comes from matching crossing assignments. -/
  support : forall x y, Not (A x y = 0) ->
    _root_.Exists fun l => _root_.Exists fun r => _root_.Exists fun i =>
      And (row l i = x) (col r i = y)

namespace IdentityGrid

variable {m n L R K : Type*} {A : Matrix m n Real} (D : IdentityGrid A L R K)

/-- Blocks with different internal labels never charge the same entry. -/
theorem disjoint : Function.Injective (blockAddress
    (fun a : Prod L R => D.row a.1) (fun a => D.col a.2)) := by
  intro x y h
  have hr := D.injRow x.1.1 x.2.1 y.1.1 y.2.1 (congrArg Prod.fst h)
  have hc := D.injCol x.1.2 x.2.2 y.1.2 y.2.2 (congrArg Prod.snd h)
  exact Prod.ext (Prod.ext hr.1 hc.1) (Prod.ext hr.2 hc.2)

/-- The unsupported entries do not add to the error allowance. -/
theorem outside (x : Prod m n) (h : Not (Set.range (blockAddress
    (fun a : Prod L R => D.row a.1) (fun a => D.col a.2)) x)) :
    A x.1 x.2 = 0 := by
  by_contra ne
  have s := D.support x.1 x.2 ne
  have t := s.choose_spec.choose_spec
  exact h (_root_.Exists.intro ((s.choose, s.choose_spec.choose), t.choose, t.choose)
    (Prod.ext t.choose_spec.1 t.choose_spec.2))

/-- Every choice of internal labels gives the same identity block. -/
theorem identity [DecidableEq K] (l : L) (r : R) : A.submatrix (D.row l) (D.col r) = 1 := by
  ext i j
  rw [submatrix_apply, one_apply]
  split
  next h =>
    subst j
    exact D.unit l r i
  next h =>
    by_contra ne
    have s := D.support _ _ ne
    have t := s.choose_spec.choose_spec
    exact h ((D.injRow _ _ _ _ t.choose_spec.1).2.symm.trans
      (D.injCol _ _ _ _ t.choose_spec.2).2)

variable [Fintype K]

/-- Factor through one column block and one row block, retaining the zero padding. -/
theorem factor (l : L) (r : R) :
    A = A.submatrix id (D.col r) * A.submatrix (D.row l) id := by
  classical
  ext x y
  rw [mul_apply]
  by_cases hx : _root_.Exists fun a => _root_.Exists fun i => D.row a i = x
  next =>
    by_cases hy : _root_.Exists fun b => _root_.Exists fun j => D.col b j = y
    next =>
      rw [<- hx.choose_spec.choose_spec, <- hy.choose_spec.choose_spec]
      have hit (a : L) (b : R) (i j : K) :
          A (D.row a i) (D.col b j) = (1 : Matrix K K Real) i j :=
        congrArg (fun M => M i j) (D.identity a b)
      simp only [submatrix_apply, id_eq, hit]
      exact (congrArg (fun M : Matrix K K Real => M hx.choose_spec.choose hy.choose_spec.choose)
        (mul_one (1 : Matrix K K Real))).symm
    next =>
      have zero (i : m) : A i y = 0 := by
        by_contra ne
        have s := D.support _ _ ne
        have t := s.choose_spec.choose_spec
        exact hy (_root_.Exists.intro _ (_root_.Exists.intro _ t.choose_spec.2))
      simp [zero]
  next =>
    have zero (j : n) : A x j = 0 := by
      by_contra ne
      have s := D.support _ _ ne
      have t := s.choose_spec.choose_spec
      exact hx (_root_.Exists.intro _ (_root_.Exists.intro _ t.choose_spec.1))
    simp [zero]

include D in
/-- With nonempty internal alphabets, the rank is the crossing dimension. -/
theorem rank_eq [Fintype n] [Nonempty L] [Nonempty R] : A.rank = Fintype.card K := by
  classical
  let l : L := Classical.choice inferInstance
  let r : R := Classical.choice inferInstance
  have low := A.rank_submatrix_le (D.row l) (D.col r)
  rw [D.identity, rank_one] at low
  refine le_antisymm ?_ low
  rw [D.factor l r]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

omit [Fintype K] in
include D in
/-- A relative error on the entire array suffices, with no external
choice of a good block. The left side uses the actual target rank. -/
theorem robust [Finite K] [Fintype m] [Fintype n] [Finite L] [Finite R] [Nonempty L] [Nonempty R]
    (Z G : Matrix m n Real) {base b q : Nat} {e : Real} (hp : 2 <= base) (hq : 1 <= q)
    (den : forall i j, _root_.Exists fun c : Int => (base : Real)^b * Z i j = c)
    (high : forall i j, _root_.Exists fun c : Int => G i j = (base : Real)^q * c)
    (he : 0 <= e) (err : (A - (Z+G)).frobeniusSq <= e^2 * A.frobeniusSq) :
    (A.rank : Real) *
        ((q * Real.log base - Real.log 2) * (1-e^2) + Real.log 2 - Real.log (1+e)) <=
      (b + (q : Real)) * Z.rank * Real.log base := by
  classical
  let : Fintype K := Fintype.ofFinite K
  rw [D.rank_eq]
  exact two_error_rank_blocks A Z G (fun a : Prod L R => D.row a.1) (fun a => D.col a.2)
    D.disjoint (fun a => D.identity _ _) D.outside hp hq den high he err

end IdentityGrid

end Matrix

namespace TensorGeometry

namespace SharedCut

variable {S W : Type*} {J : W -> Type*}

/-- Product of the independent shared labels, with one default symbol for
each site not reading a given label. -/
def product [Fintype S] [Fintype W] [forall j, Fintype (J j)]
    (I : W -> S -> Prop) (z : (j : W) -> J j) :
    Tensor Real (fun _ : S => (j : W) -> J j) :=
  fun x => Finset.univ.prod fun j => shared Real (I j) (z j) (fun s => x s j)

/-- The sites on one side see this label. -/
def seen (p : S -> Prop) (I : W -> S -> Prop) (j : W) : Prop :=
  Exists fun s => And (p s) (I j s)

/-- This label is assigned to just one side. -/
def internal (a b : W -> Prop) (j : W) : Prop := And (a j) (Not (b j))

/-- Labels meeting both sides count toward the rank. -/
def crossing (a b : W -> Prop) (j : W) : Prop := And (a j) (b j)

/-- Symbols carried by the indicated subset of labels. -/
abbrev Symbols (J : W -> Type*) (a : W -> Prop) := (j : Subtype a) -> J j.val

variable (I : W -> S -> Prop) (z : (j : W) -> J j)

open Classical in
private def read (p : S -> Prop) (x : (j : W) -> J j) :
    Side p (fun _ : S => (j : W) -> J j) :=
  fun s j => if I j s.val then x j else z j

private theorem read_eq (p : S -> Prop) (x y : (j : W) -> J j) :
    read I z p x = read I z p y <-> forall j, seen p I j -> x j = y j := by
  constructor
  case mp =>
    intro h j hj
    have ht := congrFun (congrFun h (Subtype.mk hj.choose hj.choose_spec.1)) j
    simpa [read, hj.choose_spec.2] using ht
  case mpr =>
    intro h
    funext s j
    by_cases hr : I j s.val
    next =>
      simp [read, hr, h j (Exists.intro s.val (And.intro s.property hr))]
    next => simp [read, hr]

open Classical in
private def join (a b : W -> Prop) (l : Symbols J (internal a b))
    (r : Symbols J (internal b a)) (k : Symbols J (crossing a b)) (j : W) : J j :=
  if ha : a j then
    if hb : b j then k (Subtype.mk j (And.intro ha hb))
    else l (Subtype.mk j (And.intro ha hb))
  else
    if hb : b j then r (Subtype.mk j (And.intro hb ha)) else z j

private theorem left_eq (p : S -> Prop) (b : W -> Prop)
    (l l' : Symbols J (internal (seen p I) b))
    (r r' : Symbols J (internal b (seen p I)))
    (k k' : Symbols J (crossing (seen p I) b)) :
    read I z p (join z _ _ l r k) = read I z p (join z _ _ l' r' k') <->
      And (l = l') (k = k') := by
  rw [read_eq]
  constructor
  case mp =>
    intro h
    constructor
    case left =>
      funext j
      simpa [join, j.property.1, j.property.2] using h j.val j.property.1
    case right =>
      funext j
      simpa [join, j.property.1, j.property.2] using h j.val j.property.1
  case mpr =>
    intro h j hj
    rw [h.1, h.2]
    simp [join, hj]

private theorem right_eq (a : W -> Prop) (p : S -> Prop)
    (l l' : Symbols J (internal a (seen p I)))
    (r r' : Symbols J (internal (seen p I) a))
    (k k' : Symbols J (crossing a (seen p I))) :
    read I z p (join z _ _ l r k) = read I z p (join z _ _ l' r' k') <->
      And (r = r') (k = k') := by
  rw [read_eq]
  constructor
  case mp =>
    intro h
    constructor
    case left =>
      funext j
      simpa [join, j.property.1, j.property.2] using h j.val j.property.1
    case right =>
      funext j
      simpa [join, j.property.1, j.property.2] using h j.val j.property.2
  case mpr =>
    intro h j hj
    rw [h.1, h.2]
    by_cases ha : a j <;> simp [join, hj, ha]

variable [Fintype S] [Fintype W] [forall j, Fintype (J j)]

private theorem read_value (p : S -> Prop) (h : forall j, Exists (I j))
    (x : (j : W) -> J j) :
    flatten p (product I z) (read I z p x) (read I z (fun s => Not (p s)) x) = 1 := by
  classical
  let f (s : S) (j : W) := if I j s then x j else z j
  change flatten p (product I z) (fun s => f s.val) (fun s => f s.val) = 1
  rw [flatten_split]
  unfold product
  refine Finset.prod_eq_one fun j _ => ?_
  rw [shared, pushDiagonal]
  refine (Finset.sum_eq_single (x j) ?_ ?_).trans ?_
  next =>
    intro b _ hb
    apply ite_eq_right
    intro eq
    have hj := (h j).choose_spec
    exact hb (by simpa [f, hj] using congrFun eq (h j).choose)
  next =>
    simp
  exact ite_eq_left rfl

private theorem read_witness (p : S -> Prop)
    (x : Side p (fun _ : S => (j : W) -> J j))
    (y : Side (fun s => Not (p s)) (fun _ : S => (j : W) -> J j))
    (h : Not (flatten p (product I z) x y = 0)) :
    Exists fun a : (j : W) -> J j => And (read I z p a = x)
      (read I z (fun s => Not (p s)) a = y) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd p (fun _ : S => (j : W) -> J j)
  let f := e.symm (x, y)
  have each (j : W) :
      Exists fun b : J j => (fun s => if I j s then b else z j) = fun s => f s j := by
    by_contra bad
    apply h
    change product I z f = 0
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [shared, pushDiagonal]
    refine Finset.sum_eq_zero fun b _ => ?_
    exact ite_eq_right (fun eq => bad (Exists.intro b eq))
  choose a ha using each
  refine Exists.intro a ?_
  have he : (fun s j => if I j s then a j else z j) = f := by
    funext s j
    exact congrFun (ha j) s
  have eq := (congrArg e he).trans (e.apply_symm_apply (x,y))
  have l := congrArg Prod.fst eq
  have r := congrArg Prod.snd eq
  exact And.intro l r

/-- The actual blocks of a flattened product. A label has at least one
reader, so two distinct symbols never yield the same full assignment. -/
def grid (p : S -> Prop) (h : forall j, Exists (I j)) :
    Matrix.IdentityGrid (flatten p (product I z))
      (Symbols J (internal (seen p I) (seen (fun s => Not (p s)) I)))
      (Symbols J (internal (seen (fun s => Not (p s)) I) (seen p I)))
      (Symbols J (crossing (seen p I) (seen (fun s => Not (p s)) I))) := by
  classical
  let q : S -> Prop := fun s => Not (p s)
  let a := seen p I
  let b := seen q I
  let l0 : Symbols J (internal a b) := fun j => z j.val
  let r0 : Symbols J (internal b a) := fun j => z j.val
  let u (l : Symbols J (internal a b)) (k : Symbols J (crossing a b)) :=
    read I z p (join z a b l r0 k)
  let v (r : Symbols J (internal b a)) (k : Symbols J (crossing a b)) :=
    read I z q (join z a b l0 r k)
  refine Matrix.IdentityGrid.mk u v ?_ ?_ ?_ ?_
  next =>
    intro l i t j
    exact (left_eq I z p b l t r0 r0 i j).mp
  next =>
    intro r i t j
    exact (right_eq I z a q l0 l0 r t i j).mp
  next =>
    intro l r i
    have hl : u l i = read I z p (join z a b l r i) :=
      (left_eq I z p b l l r0 r i i).mpr (And.intro rfl rfl)
    have hr : v r i = read I z q (join z a b l r i) :=
      (right_eq I z a q l0 l r r i i).mpr (And.intro rfl rfl)
    rw [hl, hr]
    exact read_value I z p h _
  next =>
    intro x y hxy
    have w := read_witness I z p x y hxy
    let d := w.choose
    let l : Symbols J (internal a b) := fun j => d j.val
    let r : Symbols J (internal b a) := fun j => d j.val
    let i : Symbols J (crossing a b) := fun j => d j.val
    refine Exists.intro l (Exists.intro r (Exists.intro i (And.intro ?_ ?_)))
    next =>
      refine Eq.trans ?_ w.choose_spec.1
      refine (read_eq I z p _ _).mpr ?_
      intro j hj
      change a j at hj
      by_cases hb : b j <;> simp [join, l, i, hj, hb, d]
    next =>
      refine Eq.trans ?_ w.choose_spec.2
      refine (read_eq I z q _ _).mpr ?_
      intro j hj
      change b j at hj
      by_cases ha : a j <;> simp [join, r, i, hj, ha, d]

open Classical in
/-- The rank equals the product over exactly the labels meeting both sides. -/
theorem rank_product (p : S -> Prop) (h : forall j, Exists (I j)) :
    (flatten p (product I z)).rank =
      (Finset.univ.prod fun j : Subtype (crossing (seen p I) (seen (fun s => Not (p s)) I)) =>
        Fintype.card (J j.val)) := by
  classical
  let q := fun s => Not (p s)
  let : Nonempty (Symbols J (internal (seen p I) (seen q I))) :=
    Nonempty.intro (fun j => z j.val)
  let : Nonempty (Symbols J (internal (seen q I) (seen p I))) :=
    Nonempty.intro (fun j => z j.val)
  rw [(grid I z p h).rank_eq, Fintype.card_pi]

open Classical in
/-- Squared error on the full array is unchanged by grouping the sites. -/
theorem flatten_energy {X : S -> Type*} [forall s, Fintype (X s)] (p : S -> Prop)
    (A : Tensor Real X) :
    (flatten p A).frobeniusSq = (Finset.univ.sum fun x => (A x)^2) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd p X
  have eq := Fintype.sum_equiv e (fun x => (A x)^2)
    (fun b => (flatten p A b.1 b.2)^2) (fun x => by rw [show
      flatten p A (e x).1 (e x).2 = A x from flatten_split p A x])
  rw [Fintype.sum_prod_type] at eq
  exact eq.symm

open Classical in
/-- Robust rank under two errors, for independent shared labels of arbitrary
finite sizes. Bounds on the error are on the full tensor before any cut. -/
theorem robust_product (h : forall j, Exists (I j))
    (Z G : Tensor Real (fun _ : S => (j : W) -> J j))
    {base b q : Nat} {e : Real} (hp : 2 <= base) (hq : 1 <= q)
    (den : forall x, Exists fun c : Int => (base : Real)^b * Z x = c)
    (high : forall x, Exists fun c : Int => G x = (base : Real)^q * c)
    (he : 0 <= e)
    (err : (Finset.univ.sum fun x => (product I z x - (Z x + G x))^2) <=
      e^2 * (Finset.univ.sum fun x => (product I z x)^2)) (p : S -> Prop) :
    ((flatten p (product I z)).rank : Real) *
        ((q * Real.log base - Real.log 2) * (1-e^2) + Real.log 2 - Real.log (1+e)) <=
      (b + (q : Real)) * (flatten p Z).rank * Real.log base := by
  classical
  let right := fun s => Not (p s)
  let : Nonempty (Symbols J (internal (seen p I) (seen right I))) :=
    Nonempty.intro (fun j => z j.val)
  let : Nonempty (Symbols J (internal (seen right I) (seen p I))) :=
    Nonempty.intro (fun j => z j.val)
  let f := Equiv.piEquivPiSubtypeProd p (fun _ : S => (j : W) -> J j)
  refine (grid I z p h).robust (flatten p Z) (flatten p G) hp hq
    (fun i j => den (f.symm (i, j))) (fun i j => high (f.symm (i, j))) he ?_
  change (flatten p (product I z - (Z+G))).frobeniusSq <= _
  let X := fun _ : S => (j : W) -> J j
  exact le_trans (flatten_energy (X := X) p (product I z - (Z+G))).le
    (le_trans err (mul_le_mul_of_nonneg_left
      (flatten_energy (X := X) p (product I z)).symm.le (sq_nonneg _)))

open Classical in
/-- Theorem 2.1 in natural logarithms, multiplied by the positive
denominator. This includes the case of zero real error. -/
theorem dyadic_product (h : forall j, Exists (I j))
    (Z G : Tensor Real (fun _ : S => (j : W) -> J j))
    {b q : Nat} {e : Real} (hq : 1 <= q)
    (den : forall x, Exists fun c : Int => (2 : Real)^b * Z x = c)
    (high : forall x, Exists fun c : Int => G x = (2 : Real)^q * c)
    (he : 0 <= e) (hlt : e < 1)
    (err : (Finset.univ.sum fun x => (product I z x - (Z x + G x))^2) <=
      e^2 * (Finset.univ.sum fun x => (product I z x)^2)) (p : S -> Prop) :
    ((flatten p (product I z)).rank : Real) *
        ((1-e^2) * (q * Real.log 2 - Real.log (1+e / Real.sqrt (1-e^2)))) <=
      (b + (q : Real)) * (flatten p Z).rank * Real.log 2 := by
  have divZ (x) : Exists fun c : Int => ((2 : Nat) : Real)^b * Z x = c := by
    simpa using den x
  have divG (x) : Exists fun c : Int => G x = ((2 : Nat) : Real)^q * c := by
    simpa using high x
  have bound := robust_product I z h Z G (le_refl 2) hq divZ divG he err p
  rw [Nat.cast_ofNat] at bound
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) bound
  rcases he.eq_or_lt with h0 | hpos
  next =>
    subst e
    simp
  next => exact (Matrix.dyadic_rank_coefficient_lt q hpos hlt).le

end SharedCut

end TensorGeometry

end
