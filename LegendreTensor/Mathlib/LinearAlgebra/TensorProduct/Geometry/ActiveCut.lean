/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SharedCut

/-!
# Cut ranks in the active coordinates of a shared product

Delete the artificial coordinates at sites not reading a label. A selection
of rows and columns containing the entire support retains the same identity
grid. Error estimates apply on the selected format itself.
-/

set_option autoImplicit false

noncomputable section

namespace Matrix

namespace IdentityGrid

variable {m n L R K m' n' : Type*} {A : Matrix m n Real}

/-- Remove only zero rows and columns. Pull the grid back to the smaller
matrix, without any assumption about the error on the removed coordinates. -/
def select [Nonempty L] [Nonempty R] (D : IdentityGrid A L R K) (u : m' -> m) (v : n' -> n)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (keep : forall x y, Not (A x y = 0) -> And (Set.range u x) (Set.range v y)) :
    IdentityGrid (A.submatrix u v) L R K := by
  classical
  let l : L := Classical.choice inferInstance
  let r : R := Classical.choice inferInstance
  have hx (a : L) (i : K) : _root_.Exists fun x => u x = D.row a i :=
    (keep _ _ (by rw [D.unit a r i]; exact one_ne_zero : Not (A (D.row a i) (D.col r i) = 0))).1
  have hy (b : R) (i : K) : _root_.Exists fun y => v y = D.col b i :=
    (keep _ _ (by rw [D.unit l b i]; exact one_ne_zero : Not (A (D.row l i) (D.col b i) = 0))).2
  choose row hr using hx
  choose col hc using hy
  refine IdentityGrid.mk row col ?_ ?_ ?_ ?_
  next =>
    intro a i b j h
    exact D.injRow _ _ _ _ (by rw [<- hr, <- hr, h])
  next =>
    intro a i b j h
    exact D.injCol _ _ _ _ (by rw [<- hc, <- hc, h])
  next =>
    intro a b i
    rw [submatrix_apply, hr, hc, D.unit]
  next =>
    intro x y h
    have w := D.support (u x) (v y) h
    have t := w.choose_spec.choose_spec
    refine _root_.Exists.intro w.choose (_root_.Exists.intro w.choose_spec.choose
      (_root_.Exists.intro t.choose (And.intro (hu ?_) (hv ?_))))
    next => exact (hr _ _).trans t.choose_spec.1
    next => exact (hc _ _).trans t.choose_spec.2

end IdentityGrid

end Matrix

namespace TensorGeometry

namespace SharedCut

variable {S W : Type*} {J : W -> Type*} (I : W -> S -> Prop)

/-- Only the labels read by the site contribute to its alphabet. -/
abbrev Active (I : W -> S -> Prop) (J : W -> Type*) (s : S) :=
  Symbols J (fun j => I j s)

open Classical in
/-- The independent product of shared labels with no inactive coordinates.
A label contributes one if all its readers agree and zero otherwise. -/
def activeProduct (J : W -> Type*) [Fintype W] [forall j, Fintype (J j)] :
    Tensor Real (Active I J) :=
  fun x => Finset.univ.prod fun j => (Finset.univ.sum fun b : J j =>
    if forall (s : S) (h : I j s), x s (Subtype.mk j h) = b then (1 : Real) else 0)

variable (z : (j : W) -> J j)

open Classical in
private def pad (s : S) (x : Active I J s) (j : W) : J j :=
  if h : I j s then x (Subtype.mk j h) else z j

private def padSide (p : S -> Prop) (x : Side p (Active I J)) :
    Side p (fun _ : S => (j : W) -> J j) := fun s => pad I z s.val (x s)

private theorem padSide_injective (p : S -> Prop) :
    Function.Injective (padSide I z p) := by
  intro x y h
  funext s j
  simpa [padSide, pad, j.property] using congrFun (congrFun h s) j.val

variable [Fintype S] [Fintype W] [forall j, Fintype (J j)]

private theorem entry_pad (x : (s : S) -> Active I J s) :
    activeProduct I J x = product I z (fun s => pad I z s (x s)) := by
  classical
  apply Finset.prod_congr rfl
  intro j _
  rw [shared, pushDiagonal]
  refine Finset.sum_congr rfl fun b _ => ?_
  have test : (forall (s : S) (h : I j s), x s (Subtype.mk j h) = b) <->
      (fun s => if I j s then b else z j) = (fun s => pad I z s (x s) j) := by
    constructor
    case mp =>
      intro h
      funext s
      by_cases hs : I j s
      next => simp [pad, hs, h s hs]
      next => simp [pad, hs]
    case mpr =>
      intro h s hs
      simpa [pad, hs] using (congrFun h s).symm
  simp only [test]

private theorem active_flatten (p : S -> Prop) :
    flatten p (activeProduct I J) = (flatten p (product I z)).submatrix
      (padSide I z p) (padSide I z (fun s => Not (p s))) := by
  classical
  ext x y
  let f := Equiv.piEquivPiSubtypeProd p (Active I J)
  let a := f.symm (x, y)
  have h (d : (s : S) -> Active I J s) :
      flatten p (activeProduct I J) (f d).1 (f d).2 =
        flatten p (product I z) (padSide I z p (f d).1)
          (padSide I z (fun s => Not (p s)) (f d).2) :=
    (flatten_split p _ d).trans ((entry_pad I z d).trans
      (flatten_split p _ (fun s => pad I z s (d s))).symm)
  have t := h a
  rw [show f a = (x,y) from f.apply_symm_apply (x,y)] at t
  exact t

private theorem inactive (x : S -> (j : W) -> J j) (hne : Not (product I z x = 0))
    (s : S) (j : W) (h : Not (I j s)) : x s j = z j := by
  classical
  by_contra ne
  apply hne
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [shared, pushDiagonal]
  refine Finset.sum_eq_zero fun b _ => ite_eq_right ?_
  intro eq
  exact ne (by simpa [h] using (congrFun eq s).symm)

private theorem covers (p : S -> Prop) (x : Side p (fun _ : S => (j : W) -> J j))
    (y : Side (fun s => Not (p s)) (fun _ : S => (j : W) -> J j))
    (h : Not (flatten p (product I z) x y = 0)) :
    And (Set.range (padSide I z p) x) (Set.range (padSide I z (fun s => Not (p s))) y) := by
  classical
  let f := Equiv.piEquivPiSubtypeProd p (fun _ : S => (j : W) -> J j)
  let a := f.symm (x,y)
  have hne : Not (product I z a = 0) := h
  have keep (q : S -> Prop) : Set.range (padSide I z q)
      (fun s : Subtype q => a s.val) := by
    refine Exists.intro (fun s j => a s.val j.val) ?_
    funext s j
    by_cases hs : I j s.val
    next => simp [padSide, pad, hs]
    next => simp [padSide, pad, hs, inactive I z a hne s.val j hs]
  have pair : And (Set.range (padSide I z p) (f a).1)
      (Set.range (padSide I z (fun s => Not (p s))) (f a).2) :=
    And.intro (keep p) (keep _)
  rw [show f a = (x,y) from f.apply_symm_apply (x,y)] at pair
  exact pair

/-- The crossing grid survives the deletion of every inactive symbol. -/
def activeGrid (p : S -> Prop) (h : forall j, Exists (I j)) :
    Matrix.IdentityGrid (flatten p (activeProduct I J))
      (Symbols J (internal (seen p I) (seen (fun s => Not (p s)) I)))
      (Symbols J (internal (seen (fun s => Not (p s)) I) (seen p I)))
      (Symbols J (crossing (seen p I) (seen (fun s => Not (p s)) I))) := by
  classical
  let q := fun s => Not (p s)
  let : Nonempty (Symbols J (internal (seen p I) (seen q I))) :=
    Nonempty.intro (fun j => z j.val)
  let : Nonempty (Symbols J (internal (seen q I) (seen p I))) :=
    Nonempty.intro (fun j => z j.val)
  rw [active_flatten I z p]
  exact (grid I z p h).select _ _ (padSide_injective I z p)
    (padSide_injective I z q) (covers I z p)

variable [forall j, Nonempty (J j)]

open Classical in
/-- Exact rank of the unpadded flattening, including an empty product. -/
theorem active_rank (p : S -> Prop) (h : forall j, Exists (I j)) :
    (flatten p (activeProduct I J)).rank =
      (Finset.univ.prod fun j : Subtype (crossing (seen p I) (seen (fun s => Not (p s)) I)) =>
        Fintype.card (J j.val)) := by
  classical
  let z0 (j : W) : J j := Classical.choice inferInstance
  rw [(activeGrid I z0 p h).rank_eq, Fintype.card_pi]
open Classical in
/-- Robust rank under two errors, for independent shared labels of arbitrary
finite sizes. Bounds on the error are on the full tensor before any cut. -/
theorem active_robust (h : forall j, Exists (I j))
    (Z G : Tensor Real (Active I J))
    {base b q : Nat} {e : Real} (hp : 2 <= base) (hq : 1 <= q)
    (den : forall x, Exists fun c : Int => (base : Real)^b * Z x = c)
    (high : forall x, Exists fun c : Int => G x = (base : Real)^q * c)
    (he : 0 <= e)
    (err : (Finset.univ.sum fun x => (activeProduct I J x - (Z x + G x))^2) <=
      e^2 * (Finset.univ.sum fun x => (activeProduct I J x)^2)) (p : S -> Prop) :
    ((flatten p (activeProduct I J)).rank : Real) *
        ((q * Real.log base - Real.log 2) * (1-e^2) + Real.log 2 - Real.log (1+e)) <=
      (b + (q : Real)) * (flatten p Z).rank * Real.log base := by
  classical
  let z0 (j : W) : J j := Classical.choice inferInstance
  let f := Equiv.piEquivPiSubtypeProd p (Active I J)
  refine (activeGrid I z0 p h).robust (flatten p Z) (flatten p G) hp hq
    (fun i j => den (f.symm (i, j))) (fun i j => high (f.symm (i, j))) he ?_
  change (flatten p (activeProduct I J - (Z+G))).frobeniusSq <= _
  let X := Active I J
  exact le_trans (flatten_energy (X := X) p (activeProduct I J - (Z+G))).le
    (le_trans err (mul_le_mul_of_nonneg_left
      (flatten_energy (X := X) p (activeProduct I J)).symm.le (sq_nonneg _)))

open Classical in
/-- Theorem 2.1 in natural logarithms, multiplied by the positive
denominator. This includes the case of zero real error. -/
theorem active_dyadic (h : forall j, Exists (I j))
    (Z G : Tensor Real (Active I J))
    {b q : Nat} {e : Real} (hq : 1 <= q)
    (den : forall x, Exists fun c : Int => (2 : Real)^b * Z x = c)
    (high : forall x, Exists fun c : Int => G x = (2 : Real)^q * c)
    (he : 0 <= e) (hlt : e < 1)
    (err : (Finset.univ.sum fun x => (activeProduct I J x - (Z x + G x))^2) <=
      e^2 * (Finset.univ.sum fun x => (activeProduct I J x)^2)) (p : S -> Prop) :
    ((flatten p (activeProduct I J)).rank : Real) *
        ((1-e^2) * (q * Real.log 2 - Real.log (1+e / Real.sqrt (1-e^2)))) <=
      (b + (q : Real)) * (flatten p Z).rank * Real.log 2 := by
  have divZ (x) : Exists fun c : Int => ((2 : Nat) : Real)^b * Z x = c := by
    simpa using den x
  have divG (x) : Exists fun c : Int => G x = ((2 : Nat) : Real)^q * c := by
    simpa using high x
  have bound := active_robust I h Z G (le_refl 2) hq divZ divG he err p
  rw [Nat.cast_ofNat] at bound
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) bound
  rcases he.eq_or_lt with h0 | hpos
  next =>
    subst e
    simp
  next => exact (Matrix.dyadic_rank_coefficient_lt q hpos hlt).le

open Classical in
/-- Every cut of the approximant has positive rank. The loss in natural
log rank is bounded uniformly, independently of the cut or the alphabets. -/
theorem active_log_rank (h : forall j, Exists (I j))
    (Z G : Tensor Real (Active I J))
    {base b q : Nat} {e : Real} (hp : 2 <= base) (hq : 1 <= q)
    (den : forall x, Exists fun c : Int => (base : Real)^b * Z x = c)
    (high : forall x, Exists fun c : Int => G x = (base : Real)^q * c)
    (he : 0 <= e) (hlt : e < 1)
    (err : (Finset.univ.sum fun x => (activeProduct I J x - (Z x + G x))^2) <=
      e^2 * (Finset.univ.sum fun x => (activeProduct I J x)^2)) (p : S -> Prop) :
    And (0 < (flatten p Z).rank)
      (Real.log (flatten p (activeProduct I J)).rank - Real.log (flatten p Z).rank <=
        Real.log ((b + (q : Real)) * Real.log base) -
          Real.log ((q * Real.log base - Real.log 2) * (1-e^2) +
            Real.log 2 - Real.log (1+e))) := by
  classical
  have rank : 0 < ((flatten p (activeProduct I J)).rank : Real) := by
    rw [active_rank I p h]
    apply Nat.cast_pos.mpr
    exact Finset.prod_pos fun _ _ => Fintype.card_pos
  have pos := Matrix.two_error_log_coefficient_pos hp hq he hlt
  have pp : 0 < Real.log base := by
    apply Real.log_pos
    exact_mod_cast (show 1 < base by omega)
  have qp : 0 < (q : Real) := Nat.cast_pos.mpr (by omega)
  have dp : 0 < (b + (q : Real)) * Real.log base :=
    mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) qp) pp
  have bound := active_robust I h Z G hp hq den high he err p
  rw [mul_right_comm _ ((flatten p Z).rank : Real) (Real.log base)] at bound
  have zp : 0 < ((flatten p Z).rank : Real) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos rank pos) bound) dp.le
  have logs := Real.log_le_log (mul_pos rank pos) bound
  rw [Real.log_mul rank.ne' pos.ne', Real.log_mul dp.ne' zp.ne'] at logs
  exact And.intro (Nat.cast_pos.mp zp) (by linarith only [logs])

end SharedCut

end TensorGeometry

end
