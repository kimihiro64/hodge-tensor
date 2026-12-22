/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.FourierExchange
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.PackedBlocks

/-!
# A common list and a padded interaction for the one-sided exchange

A product of layers preserves the block inclusions for all choices
of frequencies. The same list then covers every control message.
Padding acts only on the memory and control, with a uniform choice
of the number of rows before taking polynomial closure.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

variable {I Y J W : Type} [Fintype I] [DecidableEq I] {N : Nat} [NeZero N]
  [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] {P : J -> Type}
  [forall j, Fintype (P j)] [forall j, DecidableEq (P j)]

omit [DecidableEq J] in
private theorem positive_list {B : forall j, Matrix (Prod W (P j)) (Prod W (P j)) Complex}
    {M : Matrix (Prod W Y) (Prod W Y) Complex} (h : listed P B M) (ha : 0 < Fintype.card Y) :
    0 < Finset.univ.sum (fun j => Fintype.card (P j)) := by
  refine _root_.Exists.elim h fun K hk => _root_.Exists.elim hk fun fk hb => ?_
  let _ : Fintype K := fk
  refine _root_.Exists.elim hb fun b hl => _root_.Exists.elim hl fun L hu => ?_
  refine _root_.Exists.elim hu fun U hs => ?_
  have e := splits_card hs.1
  by_contra! small
  have zero (k : K) : Fintype.card (P (b k)) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact (Finset.single_le_sum (f := fun j => Fintype.card (P j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (b k))).trans small
  have bad : Fintype.card Y = 0 := e.symm.trans (Finset.sum_eq_zero (fun k _ => zero k))
  omega

/-- All three occurrences use a single matrix. On the controlling side
the memory and message coordinates together carry the displayed list.
Only a register of the padded row width interacts with the other side. -/
def packedPass (P : J -> Type) [forall j, Fintype (P j)] [forall j, DecidableEq (P j)]
    (B : forall j, Matrix (Prod (I -> ZMod N) (P j)) (Prod (I -> ZMod N) (P j)) Complex)
    (r s : Nat) (D : Matrix (Active (I -> ZMod N) Y) (Active (I -> ZMod N) Y) Complex) : Prop :=
  _root_.Exists fun A => listed P B (regroup A) /\ packed r s (regroup A) /\ D = oneCircuit A

/-- The full register dimension includes the control message. Row
selection depends on this dimension and the list, never on the
approximating point. -/
def packedComparison (P : J -> Type) [forall j, Fintype (P j)] [forall j, DecidableEq (P j)]
    (B : forall j, Matrix (Prod (I -> ZMod N) (P j)) (Prod (I -> ZMod N) (P j)) Complex)
    (u budget s : Nat) (Y : Type) [Fintype Y] [DecidableEq Y] : Prop :=
  let a := Fintype.card (Prod Y (I -> ZMod N))
  Finset.univ.sum (fun j => Fintype.card (P j)) = s /\ 0 < s /\
  forall h : Nat, 0 < h ->
    _root_.Exists fun r : Nat => 0 < r /\
      (forall w : Nat, r*w <= a + (r-1)*s -> w < (h+1)*s /\ h*(r*w) < (h+1)*a) /\
      corrected u budget (packedPass (Y := Y) P B r s) oneExchange

set_option maxHeartbeats 1000000 in
-- The single control has a different grouping from the external message coordinates.
theorem compare_packed
    {B : forall j, Matrix (Prod (I -> ZMod N) (P j)) (Prod (I -> ZMod N) (P j)) Complex}
    {A : (I -> ZMod N) -> Matrix (Prod (I -> ZMod N) Y) (Prod (I -> ZMod N) Y) Complex -> Prop}
    {s budget u : Nat} (ha : 0 < Fintype.card (Prod Y (I -> ZMod N)))
    (size : Finset.univ.sum (fun j => Fintype.card (P j)) = s)
    (each : forall x M, A x M -> listed P B M)
    (near : corrected u budget (onePassFamily A) oneExchange) :
    packedComparison P B u budget s Y := by
  have good (D) (hD : onePassFamily A D) :
      _root_.Exists fun M => listed P B (regroup M) /\ D = oneCircuit M := by
    refine _root_.Exists.elim hD fun M hm => _root_.Exists.intro M (And.intro ?_ hm.2)
    refine _root_.Exists.elim hm.1 fun E he => ?_
    rw [he.2]
    exact block_listed B E (fun x => each x _ (he.1 x))
  have pos : 0 < s := by
    by_contra no
    have absurd := near 1 (by
      intro D hD
      refine _root_.Exists.elim (good D hD) fun M hm => ?_
      exact False.elim (no ((positive_list hm.1 ha).trans_eq size)))
    simp at absurd
  refine And.intro size (And.intro pos ?_)
  intro h hh
  refine _root_.Exists.elim (row_budget ha pos hh) fun r hr => ?_
  refine _root_.Exists.intro r (And.intro hr.1 (And.intro hr.2 ?_))
  intro p vanish
  refine near p ?_
  intro D hD
  refine _root_.Exists.elim (good D hD) fun M hm => ?_
  have pad := pack_listed hm.1 hr.1
  rw [size] at pad
  exact vanish D (_root_.Exists.intro M (And.intro hm.1 (And.intro pad hm.2)))

end
end Matrix.Joint

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open Matrix.Joint

variable {t : Nat} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The full common list has one type per choice of local types, even
when several messages use different numbers of copies. -/
def blockPrice (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (R : Letter t K -> ZMod (2 ^ t) -> Complex) (budget : Nat) : Prop :=
  forall (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t K) d)
    (S : ZMod (2 ^ t) -> Selection J) (m r : Nat),
    0 < m -> t^10 * r <= m ->
    (forall z, inClosure T r (S z) (scalar m A z)) ->
    packedComparison (TupleSpace (C := Cell t K) d)
      (tupleProduct T (readAt a) (weight R) Finset.univ.toList)
      (t^10) budget ((Finset.univ.sum d) ^ Fintype.card (Cell t K)) (Cell t K -> Fin m)

set_option maxHeartbeats 1500000 in
-- Instantiate the control decomposition with the actual cells, shifts and weights.
theorem block_price {a : Fin (8 * t) -> K} {A : Fin (8 * t) -> ZMod (2 ^ t)}
    {R : Letter t K -> ZMod (2 ^ t) -> Complex} {budget : Nat}
    (h : oneExchangePrice a A R budget) : blockPrice a A R budget := by
  classical
  intro J _ d T S m r hm hr hT
  have nonempty : Nonempty (Fin m) := Nonempty.intro (Fin.mk 0 hm)
  refine compare_packed (P := TupleSpace (C := Cell t K) d) Fintype.card_pos (tuple_card d)
    ?_ (h J d T S m r hm hr hT)
  intro y M hM
  refine Exists.elim hM fun B hb => ?_
  rw [hb.2]
  exact product_listed T (readAt a) (weight R) Finset.univ.toList B
    (S := fun c => S (memory a y c)) hb.1

end
end FiniteChannel.Dyadic.Plane
