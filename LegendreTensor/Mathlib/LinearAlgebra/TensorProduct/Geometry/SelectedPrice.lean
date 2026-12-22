/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.FixedSupport
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SupportPrice
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Exact cost and joint optimization over local supports
-/

set_option autoImplicit false

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open TensorGeometry TensorGeometry.Classes Matrix.Joint

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {t : Nat}

omit [DecidableEq K] in
private theorem memory_inj (a : Fin (8 * t) -> K) : Function.Injective (memory a) := by
  intro x y h
  funext w
  exact neg_injective (congrFun h (Sum.inr w))

omit [Field K] in
private theorem msg_card : Fintype.card (Msg t K) = 2 ^ (Fintype.card K ^ 2 * t) := by
  change Fintype.card (Prod K K -> ZMod (2^t)) = _
  rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, <- pow_mul, sq, Nat.mul_comm t]

/-- Minimum compatible weight among exact implementations, including
arbitrary repeated blocks and closure. The upper bound uses m = 1. -/
def exactCost (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t)) : Prop :=
  let M := Fintype.card K ^ 2 * t
  (Exists fun T : Templates Complex (Letter t K) (fun _ : ZMod (2^t) => 1) =>
    Exists fun S : ZMod (2^t) -> Selection (ZMod (2^t)) =>
      (forall z, inClosure T 0 (S z) (scalar 1 A z)) /\
      tupleMass (fun _ => 1) (compatible a (fun _ => 1) 1 S) = 2^M) /\
  (forall (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t K) d)
    (S : ZMod (2^t) -> Selection J) (m : Nat), 0 < m ->
    (forall z, inClosure T 0 (S z) (scalar m A z)) ->
    2^M <= tupleMass d (compatible a d m S)) /\
  (2^M)^28 = 2^(M + 27*M) /\
  (8*t < Fintype.card K -> 1024 <= t ->
    rankBill M (Fintype.card (Prod (Cell t K -> Fin 1) (Msg t K))) (t^10) (294912*t^4) <= 0)

set_option maxHeartbeats 1600000 in
-- Elaborate both cardinality comparisons with their dependent tuple indices.
theorem exact_cost (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (dist : Function.Injective (fun z => fun i : Letter t K => response A (Fintype.card K) i z)) :
    exactCost a A := by
  classical
  unfold exactCost
  intro M
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  next =>
    let d := fun _ : ZMod (2^t) => 1
    let w := fun z => fun i : Letter t K => response A (Fintype.card K) i z
    let T : Templates Complex (Letter t K) d :=
      fun z i => HSMul.hSMul (w z i) (1 : Module.End Complex (Fin 1 -> Complex))
    let S : ZMod (2^t) -> Selection (ZMod (2^t)) := fun z _ b => forall k, b k = z
    refine Exists.intro T (Exists.intro S (And.intro (fun z => unit_closure w z) ?_))
    let P := compatible a d 1 S
    have same (b : Subtype P) : Exists fun y => memory a y = b.val := by
      refine Exists.elim b.property fun y hy => Exists.intro y ?_
      funext c
      refine Exists.elim (hy c) fun n hn => Exists.elim hn fun l hl =>
        Exists.elim hl.2.2 fun k hk => ?_
      exact (hl.1 k).symm.trans hk
    let f : Msg t K -> Subtype P := fun y => Subtype.mk (memory a y)
      (Exists.intro y fun c => Exists.intro 1 (Exists.intro (fun _ => memory a y c)
        (And.intro (fun _ => rfl) (And.intro (by simp [d]) (Exists.intro 0 rfl)))))
    have bij : Function.Bijective f := by
      refine And.intro (fun x y e => memory_inj a (congrArg Subtype.val e)) ?_
      intro b
      exact Exists.elim (same b) fun y e => Exists.intro y (Subtype.ext e)
    have card : Fintype.card (Subtype P) = 2^M :=
      (Fintype.card_congr (Equiv.ofBijective f bij)).symm.trans msg_card
    change tupleMass d P = _
    simpa [tupleMass, TupleSpace, d] using card
  next =>
    intro J fj d T S m hm h
    refine Exists.elim (exact_types _ dist T S hm h) fun j hj => ?_
    let P := compatible a d m S
    let f : Msg t K -> Subtype P := fun y =>
      Subtype.mk (fun c => j (memory a y c)) (Exists.intro y fun c => (hj.2 _).2)
    have inj : Function.Injective f := by
      intro x y e
      exact memory_inj a (funext fun c => hj.1 (congrFun (congrArg Subtype.val e) c))
    let cost := fun b : Subtype P => Fintype.card (TupleSpace d b.val)
    have pos (y : Msg t K) : 1 <= cost (f y) :=
      Fintype.card_pos_iff.mpr (Nonempty.intro (fun c => Fin.mk 0 (hj.2 (memory a y c)).1))
    have sub : (Finset.univ.image f).sum cost <= Finset.univ.sum cost :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_image inj.injOn] at sub
    have low := (Finset.sum_le_sum (s := Finset.univ) (fun y _ => pos y)).trans sub
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, msg_card] at low
    exact low
  next => rw [<- pow_mul, show M * 28 = M + 27 * M by ring]
  next =>
    intro size high
    have depth : 2 ^ (13 * 0 + 10) <= t := high
    have one : (1:Nat) <= 2^(0*t) := by simp
    have pos : 0 < M := by unfold M; positivity
    have np : 0 < Fintype.card (Prod (Cell t K -> Fin 1) (Msg t K)) :=
      Fintype.card_pos_iff.mpr (Nonempty.intro ((fun _ => 0),0))
    exact paid_rank pos (memory_paid depth np (controller_bits size one))

/-- Even without a spectral point the proposed support saving requires
positive error and at least a full inverse error fraction of memory. -/
def memoryFloor (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t)) : Prop :=
  forall (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t K) d)
    (S : ZMod (2^t) -> Selection J) (m r : Nat), 0 < m -> t^10 * r <= m ->
    (forall z, inClosure T r (S z) (scalar m A z)) ->
    (tupleMass d (compatible a d m S))^28 <= 2^(Fintype.card K^2*t) ->
    0 < r /\ t^10 <= m

theorem exactCost.floor {a : Fin (8 * t) -> K} {A : Fin (8 * t) -> ZMod (2 ^ t)}
    (cost : exactCost a A) (ht : 0 < t) : memoryFloor a A := by
  intro J inst d T S m r hm hr h saving
  have pos : 0 < r := by
    by_contra! le
    have e := Nat.eq_zero_of_le_zero le
    subst r
    have big := cost.2.1 J d T S m hm h
    have gap := (Nat.pow_le_pow_left big 28).trans saving
    rw [cost.2.2.1] at gap
    have depth : 0 < Fintype.card K ^ 2 * t := by positivity
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (by omega : Fintype.card K ^ 2 * t < Fintype.card K ^ 2 * t +
        27 * (Fintype.card K ^ 2 * t))).not_ge gap
  exact And.intro pos (le_trans (Nat.le_mul_of_pos_right _ pos) hr)

/-- Select a fixed set of types at each residue and minimize the
weight of their compatible union over the entire family at once. -/
def selectedPrice (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t)) : Prop :=
  let M := Fintype.card K ^ 2 * t
  21840 <= M -> exchangePlacement M ->
    Exists fun w : Real => 0 < w /\ w <= 21/10 /\
    forall (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t K) d)
      (S : ZMod (2 ^ t) -> Selection J) (m r : Nat),
      0 < m -> t^10 * r <= m -> (forall z, inClosure T r (S z) (scalar m A z)) ->
      let ok := fun u : ZMod (2^t) -> Finset J =>
        forall z, inClosure T r (fixed (S z) (u z)) (scalar m A z)
      let weightOf := fun u : ZMod (2^t) -> Finset J => tupleMass d (fun b : Cell t K -> J =>
        Exists fun y => forall c, Membership.mem (u (memory a y c)) (b c))
      let n := Fintype.card (Prod (Cell t K -> Fin m) (Msg t K))
      Exists fun u => ok u /\ (forall z, (u z).sum d <= m) /\
        (forall v, ok v -> weightOf u <= weightOf v) /\
        (forall h : Nat, 0 < h -> jointCost w (packedBill M h (weightOf u))
          (rankBill M n (t^10) (294912*t^4))) /\
        (rankBill M n (t^10) (294912*t^4) <= 0 -> 2^M < (weightOf u)^28)

set_option maxHeartbeats 1300000 in
-- Transport the selected witness across the entire quantified cost comparison.
theorem selected_price {a : Fin (8 * t) -> K} {A : Fin (8 * t) -> ZMod (2 ^ t)}
    (price : supportPrice a A) : selectedPrice a A := by
  classical
  unfold selectedPrice
  intro M big place
  refine Exists.elim (price big place) fun w hw => Exists.intro w
    (And.intro hw.1 (And.intro hw.2.1 ?_))
  intro J fj d T S m r hm hr h ok weightOf n
  let feasible := fun k : Nat => Exists fun u => ok u /\ weightOf u = k
  have ex : Exists feasible := by
    choose u hu using fun z => fixed_closure (h z)
    exact Exists.intro _ (Exists.intro u (And.intro hu rfl))
  refine Exists.elim (Nat.find_spec ex) fun u fit => ?_
  have data (z : ZMod (2^t)) := fixed_cost (fit.1 z)
  refine Exists.intro u (And.intro fit.1 (And.intro (fun z => (data z).1)
    (And.intro ?_ ?_)))
  next =>
    intro v hv
    rw [fit.2]
    exact Nat.find_min' ex (Exists.intro v (And.intro hv rfl))
  next =>
    let L := fun z => fixed (S z) (u z)
    have eq : tupleMass d (compatible a d m L) = weightOf u := by
      unfold weightOf
      congr 1
      funext b
      exact propext (exists_congr fun y => forall_congr' fun c =>
        (data (memory a y c)).2 (b c))
    have cost := hw.2.2 J d T L m r hm hr fit.1
    dsimp only at cost
    rw [eq] at cost
    exact And.intro cost.2.2.2.1 (fun paid => (cost.2.2.2.2.1 paid).1)

end
end FiniteChannel.Dyadic.Plane
