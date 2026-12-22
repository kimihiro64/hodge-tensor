/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MatrixRoute

/-!
# The five wires of one packed pass

The row travels on the controller line. Only two short labels travel
between the controller and the table. The table also receives and
returns an external message. Its entries can be arbitrary.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

open Matrix.Joint

variable {S X Y Z : Type} [Fintype S] [Fintype X] [Fintype Y]
  [Fintype Z] {r : Nat}

/-- Output slot, straight row, input slot and the two messages. -/
def passWires (a b c d z : S) (x : X) (u : Z) (k : Fin r) :=
  tensor (pairWire Complex c z u) (tensor (pairWire Complex a c k)
    (tensor (pairWire Complex a z u)
      (tensor (pairWire Complex b z x) (pairWire Complex d z x))))

private abbrev PassStack (X Z : Type) (r : Nat) :=
  Prod Z (Prod (Fin r) (Prod Z (Prod X X)))

open Classical in
private def table [DecidableEq X] (a b c d z : S) (L : Matrix Y (Prod Z (Fin r)) Complex)
    (U : Matrix (Prod Z (Fin r)) Y Complex) (G : X -> X -> Matrix Z Z Complex)
    (s : S) (t : PassStack X Z r) (i : X) (j : Y) (o : X) (p : Y) : Complex :=
  (if s = b then (if t.2.2.2.1 = i then 1 else 0) else 1) *
    (if s = d then (if t.2.2.2.2 = o then 1 else 0) else 1) *
    (if s = a then L j (t.2.2.1,t.2.1) else 1) *
    (if s = z then G t.2.2.2.1 t.2.2.2.2 t.2.2.1 t.1 else 1) *
    (if s = c then U (t.1,t.2.1) p else 1)

omit [Fintype X] [Fintype Y] [Fintype Z] in
private theorem table_prod [DecidableEq X] (a b c d z : S) (x : X) (y : Y)
    (u : Z) (k : Fin r) (L : Matrix Y (Prod Z (Fin r)) Complex)
    (U : Matrix (Prod Z (Fin r)) Y Complex) (G : X -> X -> Matrix Z Z Complex)
    (i o m n : X) (j p : Y) (v w : Z) (h : Fin r) :
    (Finset.univ.prod fun s => table a b c d z L U G s
      (along c z u v s,along a c k h s,along a z u w s,along b z x m s,along d z x n s)
      (port b x i s) (port a y j s) (port d x o s) (port c y p s)) =
        (if m = i then 1 else 0) * (if n = o then 1 else 0) *
          L j (w,h) * G m n w v * U (v,h) p := by
  classical
  simp only [table, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp [along, port]

set_option maxHeartbeats 1200000 in
-- The single expansion distributes the local gates over five nested wire indices.
omit [Fintype Y] in
/-- One routed pass implements the exact matrix, including every row. -/
theorem routed_pass (a b c d z : S) (x : X) (y : Y) (u : Z) (k : Fin r)
    (L : Matrix Y (Prod Z (Fin r)) Complex)
    (U : Matrix (Prod Z (Fin r)) Y Complex) (G : X -> X -> Matrix Z Z Complex) :
    Routed (passWires a b c d z x u k) a b c d x y (wireStep L U G) := by
  classical
  refine Exists.intro (table a b c d z L U G) ?_
  intro i j o p
  have expansion := expands_tensor (expands_wire Complex c z u)
    (expands_tensor (expands_wire Complex a c k) (expands_tensor (expands_wire Complex a z u)
      (expands_tensor (expands_wire Complex b z x) (expands_wire Complex d z x))))
  unfold passWires
  rw [expansion (fun t => Finset.univ.prod fun s => table a b c d z L U G s (t s)
    (port b x i s) (port a y j s) (port d x o s) (port c y p s))]
  simp only [Fintype.sum_prod_type, table_prod, wireStep, Matrix.of_apply, mul_ite, ite_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul]

variable {I : Type} [Fintype I] [DecidableEq I] {N : Nat} [NeZero N] [DecidableEq Y]

omit [Fintype X] [Fintype Y] in
private theorem routed_basis (a b : S) (x : X) (y : Y) (D : Matrix X X Complex) :
    Routed (localUnit S) a b a b x (y,x) (wireBasis Y D) :=
  routed_kronecker a b x (y,x) D (Matrix.kronecker (1 : Matrix Y Y Complex) D)

omit [Fintype X] [Fintype Y] in
private theorem routed_sign [DecidableEq X] [Neg X] (a b : S) (x : X) (y : Y) :
    Routed (localUnit S) a b a b x (y,x) (wireSign X Y) := by
  unfold wireSign
  apply routed_kronecker

set_option maxHeartbeats 1400000 in
-- Elaboration preserves the full alphabets of the three passes and the local gates.
/-- The actual three-pass product uses three copies of the five wires.
The intervening bases and final sign each cost the unit class. -/
theorem product_pass_le (a b c d e p h q z w v : S)
    (y : Y) (u : Z) (k : Fin r)
    (L : Matrix (Prod Y (I -> ZMod N)) (Prod Z (Fin r)) Complex)
    (U : Matrix (Prod Z (Fin r)) (Prod Y (I -> ZMod N)) Complex)
    (G : (I -> ZMod N) -> (I -> ZMod N) -> Matrix Z Z Complex) :
    let x := (0 : I -> ZMod N)
    ofTensor (corners a b c d x y (wireProduct (wireStep L U G))) <=
      ofTensor (passWires a b e p z x u k) *
        (ofTensor (passWires e p h q w x u k) * ofTensor (passWires h q c d v x u k)) := by
  let x := (0 : I -> ZMod N)
  have left := routed_pass a b e p z x (y,x) u k L U G
  have mid := routed_pass e p h q w x (y,x) u k L U G
  have right := routed_pass h q c d v x (y,x) u k L U G
  have start := routed_basis e p x y (inverseTransform I N)
  have stop := routed_basis h q x y (transform I N)
  have last := routed_sign c d x y
  have all := left.mul (((start.mul mid).mul stop).mul (right.mul last))
  have result : ofTensor (corners a b c d x y (wireProduct (wireStep L U G))) <=
      ofTensor (passWires a b e p z x u k) *
        (((ofTensor (localUnit S) * ofTensor (passWires e p h q w x u k)) *
          ofTensor (localUnit S)) * (ofTensor (passWires h q c d v x u k) *
            ofTensor (localUnit S))) := all.corners
  rw [localUnit_class, one_mul, mul_one, mul_one] at result
  exact result

end
end TensorGeometry.Classes
