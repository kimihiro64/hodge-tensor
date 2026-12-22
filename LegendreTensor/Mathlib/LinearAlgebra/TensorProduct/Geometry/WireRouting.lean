/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExchangePrice
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MarkedContraction

/-!
# Routing a correction through its middle label

Each outer wire carries one of the two incoming or outgoing registers.
The first interior site gathers the inputs and reads the left factor.
Only the shared middle index travels to the other interior site.
All local factors multiply at a coincident site.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

variable {S F A B I J : Type} [Fintype S] [Field F]
  [Fintype A] [Fintype B] [Fintype I] [Fintype J]

open Classical in
/-- An indexed family of input assignments evaluates every contraction,
including multiplicities if several indices give the same assignment. -/
def expands (T : Tensor F (fun _ : S => A)) (x : I -> S -> A) : Prop :=
  forall g : (S -> A) -> F, Finset.univ.sum (fun a => g a * T a) =
    Finset.univ.sum fun i => g (x i)

open Classical in
/-- The assignment of a single symbol along a wire. -/
def along (a b : S) (z i : A) (s : S) := if Or (s = a) (s = b) then i else z

theorem expands_wire (F : Type) [Field F] (a b : S) (z : A) :
    expands (pairWire F a b z) (along a b z) := by
  classical
  intro g
  simp only [pairWire, shared, pushDiagonal, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  funext s
  unfold along
  split <;> simp_all

/-- Combine disjoint index sets in a single evaluation. -/
theorem expands_tensor {T : Tensor F (fun _ : S => A)} {U : Tensor F (fun _ : S => B)}
    {x : I -> S -> A} {y : J -> S -> B} (h : expands T x) (k : expands U y) :
    expands (tensor T U) (fun ij : Prod I J => fun s => (x ij.1 s,y ij.2 s)) := by
  classical
  intro g
  unfold expands at h k
  let e := Equiv.arrowProdEquivProdArrow S (fun _ => A) (fun _ => B)
  rw [<- Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  change (Finset.univ.sum fun a : S -> A => Finset.univ.sum fun b : S -> B =>
    g (fun s => (a s,b s)) * (T a * U b)) = _
  simp only [<- mul_assoc, k]
  rw [Finset.sum_comm]
  simp only [h]
  rw [Finset.sum_comm]

variable {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R]
    [DecidableEq X] [DecidableEq Y]

open Classical in
private def unused (a b : S) (x v : X) (s : S) : Complex :=
  if Not (s = a) -> Not (s = b) -> v = x then 1 else 0

omit [Fintype X] in
private theorem unused_prod (a b : S) (x : X) (v : S -> X) :
    Finset.univ.prod (fun s => unused a b x (v s) s) = idle a b x v := by
  classical
  simp [unused, Finset.prod_ite_zero, idle]

private abbrev Ports (X Y : Type) := Prod X (Prod Y X)
private abbrev Wires (R X Y : Type) :=
  Prod R (Prod X (Prod (Prod Y X) (Prod X (Prod Y X))))

open Classical in
private def gather (a b c d p q : S) (x : X) (y : Y)
    (H : Matrix (Ports X Y) R Complex) (K : Matrix R (Ports X Y) Complex) :
    LocalMap Complex (fun _ : S => Wires R X Y) (fun _ => Ports X Y) :=
  fun s z i =>
    (unused b c x z.1 s * unused a c y z.2.1 s * unused a d x z.2.2 s) *
    (if s = b then (if i.2.1 = z.1 then 1 else 0) else 1) *
    (if s = a then (if i.2.2.1 = z.2 then 1 else 0) else 1) *
    (if s = d then (if i.2.2.2.1 = z.2.2 then 1 else 0) else 1) *
    (if s = c then (if i.2.2.2.2 = (z.2.1,z.1) then 1 else 0) else 1) *
    (if s = p then H (i.2.1,i.2.2.1) i.1 else 1) *
    (if s = q then K i.1 (i.2.2.2.1,i.2.2.2.2) else 1)

omit [Fintype X] [Fintype Y] [Fintype R] in
private theorem gather_kernel (a b c d p q : S) (x : X) (y : Y) (r : R)
    (H : Matrix (Ports X Y) R Complex) (K : Matrix R (Ports X Y) Complex)
    (z : S -> Ports X Y) (j : R) (i k : X) (l m : Prod Y X) :
    kernel (gather a b c d p q x y H K) z
      (fun s => (along p q r j s,along b p x i s,along a p (y,x) l s,
        along d q x k s,along c q (y,x) m s)) =
    (idle b c x (fun s => (z s).1) * idle a c y (fun s => (z s).2.1) *
      idle a d x (fun s => (z s).2.2)) *
    (if i = (z b).1 then 1 else 0) *
    (if l = (z a).2 then 1 else 0) *
    (if k = (z d).2.2 then 1 else 0) *
    (if m = ((z c).2.1,(z c).1) then 1 else 0) *
    H (i,l) j * K j (k,m) := by
  classical
  simp only [kernel, gather, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  rw [unused_prod b c x (fun s => (z s).1), unused_prod a c y (fun s => (z s).2.1),
    unused_prod a d x (fun s => (z s).2.2)]
  simp [along]

/-- Five independent wires. Their endpoint maps may share sites. -/
def correctionWires (a b c d p q : S) (x : X) (y : Y) (r : R) :=
  tensor (pairWire Complex p q r) (tensor (pairWire Complex b p x)
    (tensor (pairWire Complex a p (y,x))
      (tensor (pairWire Complex d q x) (pairWire Complex c q (y,x)))))

set_option maxHeartbeats 1600000 in
-- Expand the five labels together, keeping the two full controller alphabets.
theorem correction_restricts (a b c d p q : S) (x : X) (y : Y) (r : R)
    (H : Matrix (Prod X (Prod Y X)) R Complex) (K : Matrix R (Prod X (Prod Y X)) Complex) :
    Restricts (corners a b c d x y (H*K)) (correctionWires a b c d p q x y r) := by
  classical
  refine Exists.intro (gather a b c d p q x y H K) ?_
  funext z
  have expansion := expands_tensor (expands_wire Complex p q r)
    (expands_tensor (expands_wire Complex b p x)
      (expands_tensor (expands_wire Complex a p (y,x))
        (expands_tensor (expands_wire Complex d q x) (expands_wire Complex c q (y,x)))))
  unfold act correctionWires
  rw [expansion (kernel (gather a b c d p q x y H K) z)]
  simp only [Fintype.sum_prod_type, gather_kernel, mul_ite, ite_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    corners, displayEntry, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

end
end TensorGeometry.Classes
