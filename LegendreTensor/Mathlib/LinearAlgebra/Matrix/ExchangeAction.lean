/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.BlockClosure
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.PlaneAction

/-!
# Controlled addition yields exchange through a single closure

The same control matrix is used three times. The memory of the
controlling side is active and the other memory passes through.
Reindexing reverses the roles of the parties for the middle step.
The target exchanges only the messages, retaining both memories.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

/-- A message and a memory register on each side. -/
abbrev Sides (X Y : Type) := Prod (Prod X Y) (Prod X Y)

/-- The target message and active memory, followed by the control label. -/
abbrev Active (X Y : Type) := Prod (Prod X Y) X

variable {X Y F G : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- Each entry lists the order of the wires at the input and output
of a controlled addition. Each side keeps its own memory. -/
def wiring (i : Fin 3) (out : Bool) (z : Sides X Y) : Prod (Active X Y) Y :=
  if i = 0 then (((z.2.1,z.1.2), z.1.1), z.2.2)
  else if i = 1 then (((if out then z.1.1 else -z.1.1, z.2.2), z.2.1), z.1.2)
  else (((z.2.1,z.1.2), -z.1.1), z.2.2)

section
variable [CommSemiring F]

/-- One controlled operation tensored with the identity on the passive memory. -/
def useControl (A : Matrix (Active X Y) (Active X Y) F) (i : Fin 3) :
    Matrix (Sides X Y) (Sides X Y) F :=
  (kronecker A (1 : Matrix Y Y F)).submatrix (wiring i false) (wiring i true)

/-- Three uses of one common matrix, including both directions of communication. -/
def circuit (A : Matrix (Active X Y) (Active X Y) F) : Matrix (Sides X Y) (Sides X Y) F :=
  ([0,1,2].map (useControl A)).prod

/-- Swap the message registers and act identically on the memory registers. -/
def exchange : Matrix (Sides X Y) (Sides X Y) F :=
  Matrix.of fun z w => if ((z.2.1,z.1.2),(z.1.1,z.2.2)) = w then 1 else 0

/-- Exact translation on the target register. -/
def addLabel (x : X) : Matrix (Prod X Y) (Prod X Y) F :=
  kronecker (Matrix.of fun b z => if b+x = z then 1 else 0) 1

private def permute (f : Sides X Y -> Sides X Y) : Matrix (Sides X Y) (Sides X Y) F :=
  Matrix.of fun z w => if f z = w then 1 else 0

private def step (i : Fin 3) (z : Sides X Y) : Sides X Y :=
  if i = 0 then (z.1,(z.2.1 + z.1.1,z.2.2))
  else if i = 1 then ((-z.1.1 + z.2.1,z.1.2),z.2)
  else (z.1,(z.2.1 + -z.1.1,z.2.2))

omit [AddCommGroup X] in
private theorem permute_mul (f g : Sides X Y -> Sides X Y) :
    permute (F := F) f * permute g = permute (fun z => g (f z)) := by
  ext z w
  simp only [mul_apply, permute, of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [Fintype X] [Fintype Y] in
private theorem gate (i : Fin 3) :
    useControl (blockDiagonal (addLabel (X := X) (Y := Y) (F := F))) i = permute (step i) := by
  ext z w
  simp only [useControl, permute, submatrix_apply, of_apply, kronecker, kroneckerMap_apply,
    blockDiagonal_apply, addLabel, Matrix.one_apply]
  by_cases h : i = 0
  next =>
    simp [wiring, step, h, mul_ite, <- ite_and, Prod.ext_iff, and_assoc,
      and_comm, and_left_comm]
  next =>
    by_cases k : i = 1 <;>
      simp [wiring, step, h, k, mul_ite, <- ite_and, Prod.ext_iff, and_assoc,
        and_comm, and_left_comm]

theorem circuit_exchange :
    circuit (blockDiagonal (addLabel (X := X) (Y := Y) (F := F))) = exchange := by
  simp only [circuit, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    gate, permute_mul]
  ext z w
  simp [permute, step, exchange, add_assoc, add_comm]

private theorem map_circuit [CommSemiring G] (f : RingHom F G)
    (A : Matrix (Active X Y) (Active X Y) F) :
    f.mapMatrix (circuit A) = circuit (f.mapMatrix A) := by
  have e (i : Fin 3) : f.mapMatrix (useControl A i) = useControl (f.mapMatrix A) i := by
    ext z w
    simp [useControl, submatrix_apply, kronecker, Matrix.one_apply, apply_ite f]
  simp only [circuit, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    map_mul, map_one, e]

end

variable [Field F]

omit [DecidableEq X] in
private theorem gate_rank (A E : Matrix (Active X Y) (Active X Y) F) (i : Fin 3) :
    (useControl (A+E) i - useControl A i).rank <= E.rank * Fintype.card Y := by
  have e : useControl (A+E) i = useControl A i + useControl E i := by
    unfold useControl kronecker
    rw [add_kronecker, submatrix_add]
    rfl
  rw [e, add_sub_cancel_left]
  refine (rank_submatrix_le _ _ _).trans ?_
  rw [rank_kronecker, rank_one]

/-- The correction is measured on both whole registers, including both memories. -/
theorem circuit_rank (A E : Matrix (Active X Y) (Active X Y) F) {u b : Nat}
    (h : u * E.rank <= b * Fintype.card (Active X Y)) :
    u * (circuit (A+E) - circuit A).rank <= 3*b * Fintype.card (Sides X Y) := by
  have e := ordered_error (useControl (A+E)) (useControl A) [0,1,2] (gate_rank A E)
  unfold circuit
  refine (Nat.mul_le_mul_left u e).trans ?_
  change u * (3 * (E.rank * Fintype.card Y)) <= _
  have k := Nat.mul_le_mul_right (3 * Fintype.card Y) h
  simp only [Active, Fintype.card_prod] at k
  simp only [Sides, Fintype.card_prod]
  nlinarith only [k]

/-- Three passes through one fixed controlled implementation. -/
def threePass (P : X -> Matrix (Prod X Y) (Prod X Y) F -> Prop)
    (D : Matrix (Sides X Y) (Sides X Y) F) : Prop :=
  _root_.Exists fun A => controlled P A /\ D = circuit A

/-- Assemble all the controls before applying the polynomial circuit.
Every pass uses the same realization of each block. -/
theorem corrected_exchange {u b : Nat} {P : X -> Matrix (Prod X Y) (Prod X Y) F -> Prop}
    (h : forall x, corrected u b (P x) (addLabel x)) :
    corrected u (3*b) (threePass P) exchange := by
  intro p vanish
  let L : Matrix (Active X Y) (Active X Y)
      (MvPolynomial (Prod (Active X Y) (Active X Y)) F) :=
    Matrix.of fun i j => MvPolynomial.X (i,j)
  let q := MvPolynomial.aeval (fun i : Prod (Sides X Y) (Sides X Y) =>
    circuit L i.1 i.2) p
  have evaluate (A : Matrix (Active X Y) (Active X Y) F) :
      MvPolynomial.eval (fun i : Prod (Active X Y) (Active X Y) => A i.1 i.2) q =
        MvPolynomial.eval (fun i => circuit A i.1 i.2) p := by
    let f := MvPolynomial.eval (fun i : Prod (Active X Y) (Active X Y) => A i.1 i.2)
    have e : f.mapMatrix L = A := by
      ext i j
      simp [L, f]
    have eq := map_circuit f L
    rw [e] at eq
    unfold q
    rw [evaluate_test, <- eq]
    rfl
  have z := controlled_corrected h q (by
    intro A ha E he
    rw [evaluate]
    have v := vanish _ (_root_.Exists.intro A (And.intro ha rfl)) _ (circuit_rank A E he)
    rw [add_sub_cancel] at v
    exact v)
  rw [evaluate, circuit_exchange] at z
  exact z

end
end Matrix.Joint

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open Matrix.Joint

variable {t m : Nat} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- One implementation of the external translation, with zero local
error and a choice of permitted blocks at every actual stored cell. -/
def implemented (a : Fin (8 * t) -> K) (R : Letter t K -> ZMod (2 ^ t) -> Complex)
    {J : Type} {d : J -> Nat} (T : Templates Complex (Letter t K) d)
    (S : ZMod (2 ^ t) -> Selection J) (y : Msg t K)
    (U : Matrix (State t m K) (State t m K) Complex) : Prop :=
  Exists fun B : Cell t K -> Letter t K -> Matrix (Fin m) (Fin m) Complex =>
    (forall c, approximant T 0 (S (memory a y c)) (B c)) /\
    U = (Finset.univ.toList.map fun v => layer (readAt a v) (weight R v) B).prod

/-- Relative error comparison on the full two-party exchange. The
polynomial tests see all control values and memory coordinates. -/
def exchangePrice (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (R : Letter t K -> ZMod (2 ^ t) -> Complex) (budget : Nat) : Prop :=
  forall (J : Type) (d : J -> Nat) (T : Templates Complex (Letter t K) d)
    (S : ZMod (2 ^ t) -> Selection J) (m r : Nat),
    0 < m -> t^10 * r <= m ->
    (forall z, inClosure T r (S z) (scalar m A z)) ->
    corrected (t^10) budget (threePass (implemented (m := m) a R T S)) exchange

set_option maxHeartbeats 950000 in
-- Propagate the single shared block family on the whole product of registers.
theorem exchange_price {a : Fin (8 * t) -> K} {A : Fin (8 * t) -> ZMod (2 ^ t)}
    {R : Letter t K -> ZMod (2 ^ t) -> Complex} {budget : Nat}
    (h : operatorPrice a A R budget) : exchangePrice a A R (3*budget) := by
  intro J d T S m r hm hr hT
  apply corrected_exchange
  intro y p vanish
  refine h J d T S m r hm hr hT y p ?_
  intro B hb E he
  exact vanish _ (Exists.intro B (And.intro hb rfl)) E he

end
end FiniteChannel.Dyadic.Plane
