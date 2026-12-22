/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.WireExchange

/-!
# Charging only compatible tuples of local types

Retain the local selection witnesses while building the list for all
layers. A tuple can be used only if one control message permits every
component. The list contains the tuple once, with all its copies kept
in the split action.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

variable {F J W C I V D : Type} [Field F] [CharZero F] [Fintype W] [DecidableEq W]
    [Fintype C] [DecidableEq C] [Fintype D] {d : J -> Nat} {m : Nat}

/-- One copy of the indicated type occurs in an allowed decomposition
of the actual memory dimension. -/
def permits (d : J -> Nat) (m : Nat) (S : Selection J) (j : J) : Prop :=
  _root_.Exists fun n : Nat => _root_.Exists fun b : Fin n -> J =>
    S n b /\ (Finset.univ.sum fun k => d (b k)) = m /\
      _root_.Exists fun i : Fin n => b i = j

open Classical in
/-- Weighted size of a set of type tuples, excluding repetitions. -/
def tupleMass [Fintype J] (d : J -> Nat) (P : (C -> J) -> Prop) : Nat :=
  Finset.univ.sum fun b : Subtype P => Fintype.card (TupleSpace d b.val)

theorem tupleMass_partition [Fintype J] (d : J -> Nat) (P : (C -> J) -> Prop) :
    tupleMass d P + tupleMass d (fun b => Not (P b)) =
      (Finset.univ.sum d) ^ Fintype.card C := by
  classical
  rw [<- tuple_card (C := C) d, <- Equiv.sum_comp (Equiv.sumCompl P), Fintype.sum_sum_type]
  simp only [tupleMass, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
  congr 3
  apply Subsingleton.elim

theorem tupleMass_le [Fintype J] (d : J -> Nat) (P : (C -> J) -> Prop) :
    tupleMass d P <= (Finset.univ.sum d) ^ Fintype.card C := by
  rw [<- tupleMass_partition d P]
  exact Nat.le_add_right _ _

set_option maxHeartbeats 1300000 in
-- One allowed index for each split inclusion is shared by the entire product.
theorem product_listed_on (T : Templates F I d) (w : V -> D -> C -> Option I)
    (R : V -> D -> Matrix W W F) (vs : List V) (A : C -> I -> Matrix (Fin m) (Fin m) F)
    {S : C -> Selection J} (h : forall c, approximant T 0 (S c) (A c))
    (P : (C -> J) -> Prop)
    (accept : forall b : C -> J, (forall c, permits d m (S c) (b c)) -> P b) :
    listed (fun b : Subtype P => TupleSpace d b.val)
      (fun b => tupleProduct T w R vs b.val)
      (vs.map fun v => layer (w v) (R v) A).prod := by
  choose n b L U data using fun c => exact_splits (h c)
  let K := (c : C) -> Fin (n c)
  let pick := fun k : K => fun c => b c (k c)
  have ok (k : K) : P (pick k) := by
    refine accept _ fun c => _root_.Exists.intro (n c) (_root_.Exists.intro (b c)
      (And.intro (data c).1 (And.intro ?_ (_root_.Exists.intro (k c) rfl))))
    simpa only [Fintype.card_fin] using splits_card (data c).2.1
  refine _root_.Exists.intro K (_root_.Exists.intro (inferInstance : Fintype K)
    (_root_.Exists.intro (fun k => Subtype.mk (pick k) (ok k)) (_root_.Exists.intro
      (fun k => parallelMap fun c => L c (k c))
      (_root_.Exists.intro (fun k => parallelMap fun c => U c (k c)) (And.intro ?_ ?_)))))
  next => exact parallel_splits L U (fun c => (data c).2.1)
  next =>
    intro k
    let E := kronecker (1 : Matrix W W F) (parallelMap fun c => L c (k c))
    have one (v : V) : layer (w v) (R v) A * E = E * tupleLayer T (w v) (R v) (pick k) := by
      unfold E layer tupleLayer
      rw [Matrix.sum_mul, Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold kronecker
      rw [<- mul_kronecker_mul, <- mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        parallelMap_mul, parallelMap_mul]
      congr 2
      funext c
      cases w v j c with
      | none => simp
      | some i => exact (data c).2.2 (k c) i
    change (vs.map fun v => layer (w v) (R v) A).prod * E = E * tupleProduct T w R vs (pick k)
    unfold tupleProduct
    induction vs with
    | nil => simp
    | cons v vs ih =>
      rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, <- Matrix.mul_assoc,
        one v, Matrix.mul_assoc, List.map_cons, List.prod_cons]

end
end Matrix.Joint

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open Matrix.Joint

variable {t : Nat} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- A single message must permit the entire tuple. This is a predicate on
tuples, so messages with overlapping supports never duplicate a type. -/
def compatible (a : Fin (8 * t) -> K) {J : Type} (d : J -> Nat) (m : Nat)
    (S : ZMod (2 ^ t) -> Selection J) (b : Cell t K -> J) : Prop :=
  Exists fun y : Msg t K => forall c, permits d m (S (memory a y c)) (b c)

set_option maxHeartbeats 1800000 in
-- Keep one support during the passage through all control blocks and closure.
theorem compatible_wires {a : Fin (8 * t) -> K} {A : Fin (8 * t) -> ZMod (2 ^ t)}
    {R : Letter t K -> ZMod (2 ^ t) -> Complex} {budget : Nat}
    (h : oneExchangePrice a A R budget)
    (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t K) d)
    (S : ZMod (2 ^ t) -> Selection J) (m r : Nat) (hm : 0 < m) (hr : t^10 * r <= m)
    (ht : forall z, inClosure T r (S z) (scalar m A z)) :
    wireComparison (Prod K K) (2^t) (Cell t K -> Fin m)
      (t^10) budget (tupleMass d (compatible a d m S)) := by
  classical
  have nonempty : Nonempty (Fin m) := Nonempty.intro (Fin.mk 0 hm)
  let P := compatible a d m S
  let B := fun b : Subtype P => tupleProduct T (readAt a) (weight R) Finset.univ.toList b.val
  refine wire_comparison (P := fun b : Subtype P => TupleSpace d b.val) (B := B) ?_
  refine compare_packed Fintype.card_pos rfl ?_ (h J d T S m r hm hr ht)
  intro y M hM
  refine Exists.elim hM fun E he => ?_
  rw [he.2]
  exact product_listed_on T (readAt a) (weight R) Finset.univ.toList E
    (S := fun c => S (memory a y c)) he.1 P (fun _ allow => Exists.intro y allow)

end
end FiniteChannel.Dyadic.Plane
