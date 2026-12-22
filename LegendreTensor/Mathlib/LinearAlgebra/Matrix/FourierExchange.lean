/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.ExchangeAction

/-!
# Exchange with the same side controlling all three operations

Use the product of the two character transforms to turn the middle
addition into subtraction in the opposite direction. Each operation
retains exactly one memory on the control side. The choice of the
controlled block operator is shared between all three uses.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

variable {I Y : Type} {N : Nat} [NeZero N] [Fintype I] [DecidableEq I]
  [Fintype Y] [DecidableEq Y]

/-- The character of the coordinate pairing on a product of cyclic groups. -/
def pairing (x y : I -> ZMod N) : Complex :=
  ZMod.stdAddChar (Finset.univ.sum fun i => x i * y i)

omit [DecidableEq I] in
private theorem symmetry (x y : I -> ZMod N) : pairing x y = pairing y x := by
  simp only [pairing, mul_comm]

omit [DecidableEq I] in
private theorem linear (x y z : I -> ZMod N) :
    pairing (x+y) z = pairing x z * pairing y z := by
  simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

private theorem orthogonal (x : I -> ZMod N) (hx : Not (x = 0)) :
    Finset.univ.sum (fun y => pairing x y) = 0 := by
  have e : _root_.Exists fun i => Not (x i = 0) := by
    by_contra! bad
    exact hx (funext bad)
  refine Exists.elim e fun i hi => ?_
  let a : I -> ZMod N := Pi.single i 1
  have ne : Not (pairing x a = 1) := by
    have key : pairing x a = ZMod.stdAddChar (x i) := by
      simp [pairing, a, Pi.single_apply]
    rw [key]
    exact fun h => hi (ZMod.injective_stdAddChar
      (h.trans (ZMod.stdAddChar (N := N)).map_zero_eq_one.symm))
  let s := Finset.univ.sum (fun y => pairing x y)
  have eq : pairing x a * s = s := by
    unfold s
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ ?_
    intro y
    change pairing x a * pairing x y = pairing x (a+y)
    rw [symmetry x (a+y), linear, symmetry a x, symmetry y x]
  exact (mul_eq_zero.mp (show (pairing x a - 1) * s = 0 by
    rw [sub_mul, one_mul, eq, sub_self])).resolve_left (sub_ne_zero.mpr ne)

/-- The local character matrix. -/
def transform (I : Type) (N : Nat) [NeZero N] [Fintype I] :
    Matrix (I -> ZMod N) (I -> ZMod N) Complex := Matrix.of pairing

/-- Invert the local transform by reversing signs and dividing by the
full message count. -/
def inverseTransform (I : Type) (N : Nat) [NeZero N] [Fintype I] [DecidableEq I] :
    Matrix (I -> ZMod N) (I -> ZMod N) Complex :=
  Matrix.of fun x y => pairing (-x) y / (Fintype.card (I -> ZMod N) : Complex)

theorem inverse_transform : inverseTransform I N * transform I N = 1 := by
  ext x z
  have factor (y : I -> ZMod N) : inverseTransform I N x y * transform I N y z =
      pairing (-x+z) y / (Fintype.card (I -> ZMod N) : Complex) := by
    simp only [inverseTransform, transform, of_apply, linear, div_mul_eq_mul_div]
    rw [symmetry y z]
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [factor, <- Finset.sum_div]
  by_cases e : x = z
  next =>
    subst z
    simp [pairing, AddChar.map_zero_eq_one]
  next =>
    have ne : Not (-x+z = 0) := by
      intro h
      exact e (neg_injective ((eq_neg_of_add_eq_zero_left h)))
    rw [orthogonal _ ne, zero_div, ite_eq_right e]

/-- Two independent local changes of basis, each leaving the auxiliary
memory untouched. -/
def both {X : Type} (Y : Type) [DecidableEq Y] (U : Matrix X X Complex) :
    Matrix (Active X Y) (Active X Y) Complex :=
  kronecker (kronecker U (1 : Matrix Y Y Complex)) U

theorem both_inverse : both Y (inverseTransform I N) * both Y (transform I N) = 1 := by
  unfold both kronecker
  rw [<- mul_kronecker_mul, <- mul_kronecker_mul, inverse_transform, Matrix.one_mul,
    one_kronecker_one, one_kronecker_one]

section
variable {X : Type} [AddCommGroup X] [DecidableEq X] [Fintype X]

private def pull (f : Active X Y -> Active X Y) :
    Matrix (Active X Y) (Active X Y) Complex :=
  Matrix.of fun z w => if f z = w then 1 else 0

private def plus (z : Active X Y) : Active X Y := ((z.1.1 + z.2, z.1.2), z.2)

private def minus (z : Active X Y) : Active X Y := (z.1, z.2 - z.1.1)

private def sign (z : Active X Y) : Active X Y := (z.1, -z.2)

/-- Exchange the labels while preserving the sole auxiliary memory. -/
def oneExchange : Matrix (Active X Y) (Active X Y) Complex :=
  Matrix.of fun z w => if ((z.2,z.1.2),z.1.1) = w then 1 else 0

omit [Fintype X] [Fintype Y] in
private theorem plus_eq :
    blockDiagonal (addLabel (X := X) (Y := Y) (F := Complex)) = pull plus := by
  ext z w
  simp [pull, plus, blockDiagonal_apply, addLabel, kronecker, Matrix.one_apply, mul_ite,
    <- ite_and, Prod.ext_iff, and_comm, and_left_comm]

omit [AddCommGroup X] in
private theorem pull_mul (f g : Active X Y -> Active X Y) :
    pull f * pull g = pull (fun z => g (f z)) := by
  ext z w
  simp only [mul_apply, pull, of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end

private theorem intertwine :
    pull plus * both Y (transform I N) = both Y (transform I N) * pull minus := by
  ext z w
  have e (v : Active (I -> ZMod N) Y) : minus v = w <-> (w.1, w.2+w.1.1) = v := by
    constructor
    next =>
      intro h
      rw [<- h]
      simp [minus]
    next =>
      intro h
      rw [<- h]
      simp [minus]
  simp only [Matrix.mul_apply, pull, of_apply, e, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [both, kronecker, kroneckerMap_apply, transform, of_apply, plus]
  rw [symmetry z.2 (w.2 + w.1.1), linear, linear, symmetry w.2 z.2, symmetry w.1.1 z.2]
  ring

private theorem reverse_gate :
    both Y (inverseTransform I N) * pull plus * both Y (transform I N) = pull minus := by
  rw [Matrix.mul_assoc, intertwine, <- Matrix.mul_assoc, both_inverse, Matrix.one_mul]

/-- All three uses have the same controller. The outer factors of
the middle use are products of local character matrices. -/
def oneCircuit (A : Matrix (Active (I -> ZMod N) Y) (Active (I -> ZMod N) Y) Complex) :=
  A * ((both Y (inverseTransform I N) * A * both Y (transform I N)) * (A * pull sign))

theorem oneCircuit_exchange :
    oneCircuit (blockDiagonal (addLabel (X := I -> ZMod N) (Y := Y) (F := Complex))) =
      oneExchange := by
  rw [oneCircuit, plus_eq, reverse_gate, pull_mul, pull_mul, pull_mul]
  ext z w
  simp [pull, plus, minus, sign, oneExchange, sub_eq_add_neg, add_assoc, add_comm]

section
variable {Z : Type} [Fintype Z] [DecidableEq Z]

private def pass (L R S A : Matrix Z Z Complex) (i : Fin 3) :=
  if i = 0 then A else if i = 1 then L * A * R else A * S

omit [DecidableEq Z] in
private theorem pass_error (L R S A E : Matrix Z Z Complex) (i : Fin 3) :
    (pass L R S (A+E) i - pass L R S A i).rank <= E.rank := by
  unfold pass
  split
  next => rw [add_sub_cancel_left]
  next =>
    split
    next =>
      rw [Matrix.mul_add, Matrix.add_mul, add_sub_cancel_left]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    next =>
      rw [Matrix.add_mul, add_sub_cancel_left]
      exact rank_mul_le_left _ _

private theorem triple_error (L R S A E : Matrix Z Z Complex) :
    ((A+E) * ((L * (A+E) * R) * ((A+E) * S)) -
      A * ((L * A * R) * (A * S))).rank <= 3 * E.rank := by
  have h := ordered_error (pass L R S (A+E)) (pass L R S A) [0,1,2] (pass_error L R S A E)
  simpa [pass] using h

private theorem evaluate_product (L R S : Matrix Z Z Complex)
    (p : MvPolynomial (Prod Z Z) Complex) :
    _root_.Exists fun q : MvPolynomial (Prod Z Z) Complex =>
    forall A : Matrix Z Z Complex,
      MvPolynomial.eval (fun i => A i.1 i.2) q =
      MvPolynomial.eval (fun i => (A * ((L * A * R) * (A * S))) i.1 i.2) p := by
  let U : Matrix Z Z (MvPolynomial (Prod Z Z) Complex) := Matrix.of fun i j =>
    MvPolynomial.X (i,j)
  let c : RingHom Complex (MvPolynomial (Prod Z Z) Complex) := MvPolynomial.C
  let P := U * ((c.mapMatrix L * U * c.mapMatrix R) * (U * c.mapMatrix S))
  refine _root_.Exists.intro (MvPolynomial.aeval (fun i : Prod Z Z => P i.1 i.2) p) ?_
  intro A
  let f := MvPolynomial.eval (fun i : Prod Z Z => A i.1 i.2)
  have e : f.mapMatrix U = A := by
    ext i j
    simp [f, U]
  have k (M : Matrix Z Z Complex) : f.mapMatrix (c.mapMatrix M) = M := by
    ext i j
    simp [f, c]
  have eq : f.mapMatrix P = A * ((L * A * R) * (A * S)) := by
    simp only [P, map_mul, e, k]
  rw [evaluate_test, <- eq]
  rfl

end

/-- Three uses of a single block diagonal operator interspersed with
local transforms, all controlling from the same side. -/
def onePassFamily (P : (I -> ZMod N) -> Matrix (Prod (I -> ZMod N) Y)
    (Prod (I -> ZMod N) Y) Complex -> Prop)
    (D : Matrix (Active (I -> ZMod N) Y) (Active (I -> ZMod N) Y) Complex) : Prop :=
  _root_.Exists fun A => controlled P A /\ D = oneCircuit A

theorem one_corrected_exchange {u b : Nat}
    {P : (I -> ZMod N) -> Matrix (Prod (I -> ZMod N) Y) (Prod (I -> ZMod N) Y) Complex -> Prop}
    (h : forall x, corrected u b (P x) (addLabel x)) :
    corrected u (3*b) (onePassFamily P) oneExchange := by
  intro p vanish
  let L := both Y (inverseTransform I N)
  let R := both Y (transform I N)
  let S := pull (X := I -> ZMod N) (Y := Y) sign
  refine _root_.Exists.elim (evaluate_product L R S p) fun q eval => ?_
  have ev (A : Matrix (Active (I -> ZMod N) Y) (Active (I -> ZMod N) Y) Complex) :
      MvPolynomial.eval (fun i => A i.1 i.2) q =
        MvPolynomial.eval (fun i => oneCircuit A i.1 i.2) p := eval A
  have z := controlled_corrected h q (by
    intro A ha E he
    rw [ev]
    have bound : u * (oneCircuit (A+E) - oneCircuit A).rank <=
        3*b * Fintype.card (Active (I -> ZMod N) Y) := by
      refine (Nat.mul_le_mul_left u (triple_error L R S A E)).trans ?_
      rw [Nat.mul_left_comm, Nat.mul_assoc 3 b]
      exact Nat.mul_le_mul_left 3 he
    have v := vanish _ (_root_.Exists.intro A (And.intro ha rfl)) _ bound
    rw [add_sub_cancel] at v
    exact v)
  rw [ev, oneCircuit_exchange] at z
  exact z

end
end Matrix.Joint

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open Matrix.Joint

variable {t : Nat} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The exact same block family is used on one party at every step.
The other party has only a message register. -/
def oneExchangePrice (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (R : Letter t K -> ZMod (2 ^ t) -> Complex) (budget : Nat) : Prop :=
  forall (J : Type) (d : J -> Nat) (T : Templates Complex (Letter t K) d)
    (S : ZMod (2 ^ t) -> Selection J) (m r : Nat),
    0 < m -> t^10 * r <= m ->
    (forall z, inClosure T r (S z) (scalar m A z)) ->
    corrected (t^10) budget (onePassFamily (implemented (m := m) a R T S)) oneExchange

theorem one_exchange_price {a : Fin (8 * t) -> K} {A : Fin (8 * t) -> ZMod (2 ^ t)}
    {R : Letter t K -> ZMod (2 ^ t) -> Complex} {budget : Nat}
    (h : operatorPrice a A R budget) : oneExchangePrice a A R (3*budget) := by
  intro J d T S m r hm hr hT
  apply one_corrected_exchange
  intro y p vanish
  refine h J d T S m r hm hr hT y p ?_
  intro B hb E he
  exact vanish _ (Exists.intro B (And.intro hb rfl)) E he

end
end FiniteChannel.Dyadic.Plane
