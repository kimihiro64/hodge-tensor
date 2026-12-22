/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.ExchangeBlocks
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.RankProduct

/-!
# Wires for a packed exchange and a rank correction

The first index is the external message. The second index combines
the entire memory with the control message. In a pass the row goes
straight across, and the two short indices meet the external message.
All transforms between passes factor across these two registers.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

variable {F W X Y Z : Type} [Field F] [Fintype W] [Fintype Y] [Fintype Z]
    [Fintype X] {r : Nat}

/-- The same row occurs at both ends. The middle table sees only the
outgoing and returning short labels and the two external endpoints. -/
def wireStep (L : Matrix Y (Prod Z (Fin r)) F) (U : Matrix (Prod Z (Fin r)) Y F)
    (G : W -> W -> Matrix Z Z F) : Matrix (Prod W Y) (Prod W Y) F :=
  Matrix.of fun p q => Finset.univ.sum fun v : Z => Finset.univ.sum fun k : Fin r =>
    Finset.univ.sum fun u : Z => L p.2 (u,k) * G p.1 q.1 u v * U (v,k) q.2

omit [Fintype W] [Fintype Y] in
theorem wireStep_eq (M : Matrix (Prod W Y) (Prod W Y) F)
    (L : Matrix Y (Prod Z (Fin r)) F) (U : Matrix (Prod Z (Fin r)) Y F)
    (G : W -> W -> Matrix Z Z F)
    (e : forall i j, piece M i j = L * kronecker (G i j) (1 : Matrix (Fin r) (Fin r) F) * U) :
    M = wireStep L U G := by
  ext p q
  change piece M p.1 q.1 p.2 q.2 = _
  rw [e]
  simp [wireStep, Matrix.mul_apply, Fintype.sum_prod_type, kronecker, Matrix.one_apply,
    mul_ite, Finset.sum_mul]

theorem regroup_mul (M N : Matrix (Prod (Prod W Y) X) (Prod (Prod W Y) X) F) :
    regroup (M * N) = regroup M * regroup N := by
  ext p q
  simp only [regroup, submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv (Equiv.prodAssoc W Y X) _ _ (fun _ => rfl)

/-- The correction gathers both inputs and sends one label of length
equal to the original rank. Zero rank uses an empty middle index. -/
theorem regroup_error (E : Matrix (Prod (Prod W Y) X) (Prod (Prod W Y) X) F) :
    _root_.Exists fun L : Matrix (Prod W (Prod Y X)) (Fin E.rank) F =>
    _root_.Exists fun U : Matrix (Fin E.rank) (Prod W (Prod Y X)) F =>
      regroup E = L * U := by
  refine _root_.Exists.elim (factorsThrough_rank_identity E).1 fun L hl => ?_
  refine _root_.Exists.elim hl fun U he => ?_
  rw [Matrix.mul_one] at he
  let a := (Equiv.prodAssoc W Y X).symm
  refine _root_.Exists.intro (L.submatrix a id) (_root_.Exists.intro (U.submatrix id a) ?_)
  exact (congrArg regroup he).trans (by ext; simp [regroup, a, Matrix.mul_apply])

variable {I : Type} {N : Nat} [Fintype I] [DecidableEq I] [NeZero N] [DecidableEq Y]

/-- Change basis independently on each message register. -/
def wireBasis (Y : Type) [DecidableEq Y] (U : Matrix X X Complex) :=
  kronecker U (kronecker (1 : Matrix Y Y Complex) U)

/-- Only the control message changes sign at the very end. -/
def wireSign (X Y : Type) [DecidableEq X] [Neg X] [DecidableEq Y] :=
  kronecker (1 : Matrix X X Complex) (kronecker (1 : Matrix Y Y Complex)
    (Matrix.of fun i j : X => if -i = j then (1 : Complex) else 0))

/-- Three copies of a single table and local basis changes. -/
def wireProduct (B : Matrix (Prod (I -> ZMod N) (Prod Y (I -> ZMod N)))
    (Prod (I -> ZMod N) (Prod Y (I -> ZMod N))) Complex) :=
  B * ((wireBasis Y (inverseTransform I N) * B * wireBasis Y (transform I N)) *
    (B * wireSign (I -> ZMod N) Y))

omit [Fintype X] [Fintype Y] in
private theorem regroup_both (U : Matrix X X Complex) :
    regroup (both Y U) = wireBasis Y U := by
  ext p q
  simp only [regroup, both, wireBasis, kronecker, submatrix_apply, kroneckerMap_apply,
    mul_assoc]

set_option maxHeartbeats 600000 in
-- Regrouping all five matrix products also unfolds both character transforms.
theorem wireProduct_eq
    (M : Matrix (Active (I -> ZMod N) Y) (Active (I -> ZMod N) Y) Complex) :
    regroup (oneCircuit M) = wireProduct (regroup M) := by
  let D := I -> ZMod N
  let S : Matrix (Active D Y) (Active D Y) Complex :=
    Matrix.of fun i j => if (i.1,-i.2) = j then 1 else 0
  have eq : regroup S = wireSign (I -> ZMod N) Y := by
    ext p q
    simp [regroup, S, wireSign, kronecker, Matrix.one_apply, Prod.ext_iff, mul_ite,
      <- ite_and, and_assoc, and_comm, and_left_comm]
  change regroup (M * ((both Y (inverseTransform I N) * M * both Y (transform I N)) *
    (M * S))) = _
  simp only [regroup_mul, regroup_both, eq, wireProduct]

/-- The two message wires cross and every auxiliary coordinate is fixed. -/
def crossing (X Y : Type) [DecidableEq X] [DecidableEq Y] :
    Matrix (Prod X (Prod Y X)) (Prod X (Prod Y X)) Complex :=
  Matrix.of fun p q =>
    (1 : Matrix X X Complex) p.1 q.2.2 * (1 : Matrix Y Y Complex) p.2.1 q.2.1 *
      (1 : Matrix X X Complex) p.2.2 q.1

omit [Fintype X] [Fintype Y] in
theorem crossing_eq [DecidableEq X] :
    regroup (oneExchange (X := X) (Y := Y)) = crossing X Y := by
  ext p q
  simp [crossing, regroup, oneExchange, Matrix.one_apply, Prod.ext_iff, mul_ite,
    <- ite_and, and_comm, and_left_comm]

end
end Matrix.Joint
