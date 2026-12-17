/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelGeometry

/-!
# Exact recovery of a shared label from a network

For a common alphabet of size at least two, one shared label can be
recovered exactly when every cut separating its readers crosses an
input label. Additional sites and repeated sets of readers are allowed.
The construction extends the tree bound of Arithmetic tensor geometry,
Section 3. The cut obstruction allows unequal alphabet sizes.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {S : Type u} {F : Type w} {J : Type v} {I : Type*}
    [Fintype S] [Field F] [Fintype J]

/-- The cut c has a reader of p on each side. -/
def SplitsReaders (c p : S -> Prop) : Prop :=
  And (Exists fun x => And (p x) (c x)) (Exists fun y => And (p y) (Not (c y)))

/-- Every partition separating the target readers splits some input.
    The other sites may lie on either side of the partition. -/
def ConnectsReaders (p : S -> Prop) (R : I -> S -> Prop) (s : Finset I) : Prop :=
  forall c, SplitsReaders c p -> Exists fun i => And (Membership.mem s i) (SplitsReaders c (R i))

open Classical in
private theorem column_bound (p c : S -> Prop) (z : J)
    (miss : forall s, Not (c s) -> Not (p s)) : (flatten c (shared F p z)).rank <= 1 := by
  classical
  let e := Equiv.piEquivPiSubtypeProd c (fun _ => J)
  let u : Side (fun s => Not (c s)) (fun _ => J) := fun _ => z
  let M := flatten c (shared F p z)
  rw [<- Matrix.rank_transpose]
  refine le_trans (M.transpose.rank_le_card_of_support_subset {u} ?_) (Finset.card_singleton u).le
  intro col hc
  apply Finset.mem_singleton.mpr
  apply Classical.byContradiction
  intro h
  apply Function.mem_support.mp hc
  funext row
  change shared F p z (e.symm (row, col)) = 0
  rw [shared, pushDiagonal]
  apply Finset.sum_eq_zero
  intro j _
  apply ite_eq_right
  intro he
  apply h
  have k := congrArg e he
  rw [e.apply_symm_apply] at k
  have m := congrArg Prod.snd k
  change (fun i : Subtype (fun s => Not (c s)) => if p i.val then j else z) = col at m
  rw [<- m]
  exact funext (fun i => ite_eq_right (miss i.val i.property))

variable (c : S -> Prop) (l : Nonempty (Subtype c))
    (r : Nonempty (Subtype (fun s => Not (c s))))

private theorem cut_one (p : S -> Prop) (z : J) (hn : Exists p)
    (miss : Not (SplitsReaders c p)) :
    cutPoint c l r (ofTensor (shared F p z)) = 1 := by
  classical
  have ge := cutPoint_mono (F := F) c l r (one_le_shared F p hn.choose hn.choose_spec z)
  rw [map_one] at ge
  refine le_antisymm ?_ ge
  change ((flatten c (shared F p z)).rank : NNReal) <= 1
  rw [<- Nat.cast_one (R := NNReal), Nat.cast_le]
  by_cases left : Exists fun x => And (p x) (c x)
  case pos =>
    exact column_bound p c z (fun s h k => miss
      (And.intro left (Exists.intro s (And.intro k h))))
  case neg =>
    exact shared_cut_le_one p c z (fun s h k => left (Exists.intro s (And.intro k h)))

/-- A cut point charges the whole width as soon as it splits the readers.
    Two one-sided labels complete the output to a full diagonal for free. -/
theorem cutPoint_shared_split (p : S -> Prop) (z : J) (h : SplitsReaders c p) :
    cutPoint c l r (ofTensor (shared F p z)) = (Fintype.card J : NNReal) := by
  let d := fun s => Not (c s)
  let u := fun s => Or (p s) (c s)
  have left : cutPoint c l r (ofTensor (shared F c z)) = 1 :=
    cut_one c l r c z (Exists.intro h.1.choose h.1.choose_spec.2)
      (fun t => t.2.choose_spec.2 t.2.choose_spec.1)
  have right : cutPoint c l r (ofTensor (shared F d z)) = 1 :=
    cut_one c l r d z (Exists.intro h.2.choose h.2.choose_spec.2)
      (fun t => t.1.choose_spec.1 t.1.choose_spec.2)
  have m := cutPoint_mono.{u, v, w} (F := F) c l r
  have upper := m (shared_le_card p z)
  rw [map_natCast] at upper
  refine le_antisymm upper ?_
  have full := shared_product_lower (F := F) u d z h.2.choose
    (Or.inl h.2.choose_spec.1) h.2.choose_spec.2
    (fun s => (Classical.em (c s)).imp Or.inr id) (cutPoint c l r) m
  rw [right, mul_one] at full
  have mid := m (shared_union_le F p c h.1.choose h.1.choose_spec.1 h.1.choose_spec.2 z)
  rw [map_mul, left, mul_one] at mid
  exact full.trans mid

open Classical in
/-- The exact value of a shared label at a nontrivial cut. -/
theorem cutPoint_shared (p : S -> Prop) (z : J) (hn : Exists p) :
    cutPoint c l r (ofTensor (shared F p z)) =
      if SplitsReaders c p then (Fintype.card J : NNReal) else 1 := by
  split
  case isTrue h => exact cutPoint_shared_split c l r p z h
  case isFalse h => exact cut_one c l r p z hn h

open Classical in
/-- Any separating cut bounds the recoverable alphabet by the product of
    the widths of just the crossing inputs. The alphabets may differ. -/
theorem network_cut_bound {K : I -> Type v} [forall i, Fintype (K i)]
    (p : S -> Prop) (R : I -> S -> Prop) (s : Finset I) (z : J) (w : (i : I) -> K i)
    (ne : forall i, Membership.mem s i -> Exists (R i)) (sep : SplitsReaders c p)
    (h : ofTensor (shared F p z) <= s.prod (fun i => ofTensor (shared F (R i) (w i)))) :
    Fintype.card J <= s.prod (fun i =>
      if SplitsReaders c (R i) then Fintype.card (K i) else 1) := by
  have hl : Nonempty (Subtype c) :=
    Nonempty.intro (Subtype.mk sep.1.choose sep.1.choose_spec.2)
  have hr : Nonempty (Subtype (fun x => Not (c x))) :=
    Nonempty.intro (Subtype.mk sep.2.choose sep.2.choose_spec.2)
  have le := cutPoint_mono c hl hr h
  rw [cutPoint_shared_split c hl hr p z sep, map_prod] at le
  suffices ok : (Fintype.card J : NNReal) <= ((s.prod (fun i => if SplitsReaders c (R i)
      then Fintype.card (K i) else 1) : Nat) : NNReal) from Nat.cast_le.mp ok
  rw [Nat.cast_prod]
  refine le.trans_eq (Finset.prod_congr rfl ?_)
  intro i hi
  rw [cutPoint_shared c hl hr (R i) (w i) (ne i hi)]
  split <;> simp

variable {K : I -> Type v} [forall i, Fintype (K i)]

private theorem discard_inputs (F : Type w) [Field F] (R : I -> S -> Prop)
    (w : (i : I) -> K i) (s : Finset I)
    (ne : forall i, Membership.mem s i -> Exists (R i)) :
    1 <= s.prod (fun i => ofTensor (shared F (R i) (w i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have a := ne i (Finset.mem_insert_self i s)
    have b := one_le_shared F (R i) a.choose a.choose_spec (w i)
    rw [Finset.prod_insert hi]
    exact (one_mul _).symm.le.trans (mulMono b
      (ih (fun j hj => ne j (Finset.mem_insert_of_mem hj))))

private theorem grow (F : Type w) [Field F] (p : S -> Prop) (R : I -> S -> Prop)
    (z : J) (w : (i : I) -> K i) (s : Finset I)
    (ne : forall i, Membership.mem s i -> Exists (R i)) (q : S -> Prop)
    (reach : forall d : S -> Prop, (forall x, q x -> d x) ->
      (Exists fun y => And (p y) (Not (d y))) ->
      Exists fun i => And (Membership.mem s i)
        (And (SplitsReaders d (R i)) (Fintype.card J <= Fintype.card (K i)))) :
    ofTensor (shared F p z) <= ofTensor (shared F q z) *
      s.prod (fun i => ofTensor (shared F (R i) (w i))) := by
  classical
  induction s using Finset.strongInductionOn generalizing q with
  | _ s ih =>
    by_cases done : forall x, p x -> q x
    case pos =>
      have ge := discard_inputs F R w s ne
      exact (mul_one _).symm.le.trans (mulMono (shared_mono F done z) ge)
    case neg =>
      have miss := Classical.not_forall.mp done
      have pick := reach q (fun _ h => h)
        (Exists.intro miss.choose (Classical.not_imp.mp miss.choose_spec))
      let i := pick.choose
      have hi : Membership.mem s i := pick.choose_spec.1
      have meet := pick.choose_spec.2.1.1
      let a := meet.choose
      let t := fun x => Or (q x) (R i x)
      have step : ofTensor (shared F t z) <=
          ofTensor (shared F q z) * ofTensor (shared F (R i) (w i)) := by
        have join := shared_union_le F q (R i) a meet.choose_spec.2 meet.choose_spec.1 z
        have cut : ofTensor (shared F (R i) z) <= ofTensor (shared F (R i) (w i)) :=
          Restricts.shared_of_card_le (R i) a meet.choose_spec.1 z (w i) pick.choose_spec.2.2
        exact join.trans (mulMono le_rfl cut)
      have next := ih (s.erase i) (Finset.erase_ssubset hi)
        (fun j hj => ne j (Finset.mem_erase.mp hj).2) t
      rw [<- Finset.mul_prod_erase s (fun j => ofTensor (shared F (R j) (w j))) hi,
        <- mul_assoc]
      refine le_trans (next ?_) (mulMono step le_rfl)
      intro d hd y
      have e := reach d (fun x hx => hd x (Or.inl hx)) y
      refine Exists.intro e.choose (And.intro (Finset.mem_erase.mpr
        (And.intro ?_ e.choose_spec.1)) e.choose_spec.2)
      intro same
      have out := e.choose_spec.2.1.2
      apply out.choose_spec.2
      exact hd _ (Or.inr (by rw [<- same]; exact out.choose_spec.1))

/-- If the inputs wide enough to carry the target connect its readers,
    the desired tensor is a restriction. Extra and narrower inputs may
    be discarded, provided each has a reader. -/
theorem network_recover (F : Type w) [Field F] (p : S -> Prop) (R : I -> S -> Prop)
    (z : J) (w : (i : I) -> K i) (s : Finset I) (hp : Exists p)
    (ne : forall i, Membership.mem s i -> Exists (R i))
    (wide : forall d, SplitsReaders d p ->
      Exists fun i => And (Membership.mem s i)
        (And (SplitsReaders d (R i)) (Fintype.card J <= Fintype.card (K i)))) :
    ofTensor (shared F p z) <= s.prod (fun i => ofTensor (shared F (R i) (w i))) := by
  have h := grow F p R z w s ne (fun x => x = hp.choose)
    (fun d hd y => wide d (And.intro (Exists.intro hp.choose
      (And.intro hp.choose_spec (hd _ rfl))) y))
  rwa [shared_single, one_mul] at h

/-- With a common nontrivial alphabet, cut connectivity is both
    necessary and sufficient for a single target label. -/
theorem shared_network_iff (F : Type w) [Field F] (p : S -> Prop) (R : I -> S -> Prop)
    (z : J) (s : Finset I) (hp : Exists p) (two : 1 < Fintype.card J)
    (ne : forall i, Membership.mem s i -> Exists (R i)) :
    ofTensor (shared F p z) <= s.prod (fun i => ofTensor (shared F (R i) z)) <->
      ConnectsReaders p R s := by
  classical
  constructor
  case mp =>
    intro h d sep
    apply Classical.byContradiction
    intro no
    have bound := network_cut_bound d p R s z (fun _ => z) ne sep h
    rw [Finset.prod_eq_one (fun i hi => ite_eq_right
      (fun cut => no (Exists.intro i (And.intro hi cut))))] at bound
    exact two.not_ge bound
  case mpr =>
    intro h
    refine network_recover F p R z (fun _ => z) s hp ne ?_
    intro d sep
    have e := h d sep
    exact Exists.intro e.choose (And.intro e.choose_spec.1 (And.intro e.choose_spec.2 le_rfl))

omit [Fintype S] in
/-- Each essential input in a connected family is the only crossing
    input on some cut separating the target. -/
theorem essential_cut [DecidableEq I] {p : S -> Prop} {R : I -> S -> Prop}
    {s : Finset I} (conn : ConnectsReaders p R s) (i : I)
    (needed : Not (ConnectsReaders p R (s.erase i))) :
    Exists fun d => And (SplitsReaders d p) (And (SplitsReaders d (R i))
      (forall j, Membership.mem s j -> SplitsReaders d (R j) -> j = i)) := by
  have fail := Classical.not_forall.mp needed
  have h := Classical.not_imp.mp fail.choose_spec
  have alone (j : I) (hj : Membership.mem s j) (cross : SplitsReaders fail.choose (R j)) :
      j = i := by
    apply Classical.byContradiction
    intro ne
    exact h.2 (Exists.intro j (And.intro (Finset.mem_erase.mpr (And.intro ne hj)) cross))
  have some := conn _ h.1
  have eq := alone _ some.choose_spec.1 some.choose_spec.2
  exact Exists.intro fail.choose (And.intro h.1 (And.intro
    (Eq.mp (congrArg (fun j => SplitsReaders fail.choose (R j)) eq) some.choose_spec.2) alone))

/-- On an inclusion-minimal connecting family, exact recovery for
    unequal alphabets is equivalent to the bottleneck width test.
    This includes a tree spanning its vertices. -/
theorem minimal_network_iff [DecidableEq I] (F : Type w) [Field F]
    (p : S -> Prop) (R : I -> S -> Prop) (z : J) (w : (i : I) -> K i) (s : Finset I)
    (hp : Exists p) (ne : forall i, Membership.mem s i -> Exists (R i))
    (conn : ConnectsReaders p R s)
    (minimal : forall i, Membership.mem s i -> Not (ConnectsReaders p R (s.erase i))) :
    ofTensor (shared F p z) <= s.prod (fun i => ofTensor (shared F (R i) (w i))) <->
      forall i, Membership.mem s i -> Fintype.card J <= Fintype.card (K i) := by
  classical
  constructor
  case mp =>
    intro h i hi
    have e := essential_cut conn i (minimal i hi)
    have b := network_cut_bound e.choose p R s z w ne e.choose_spec.1 h
    rw [Finset.prod_eq_single i (fun j hj neq =>
      ite_eq_right (fun split => neq (e.choose_spec.2.2 j hj split))) (by simp [hi]),
      ite_eq_left e.choose_spec.2.1] at b
    exact b
  case mpr =>
    intro h
    refine network_recover F p R z w s hp ne ?_
    intro d sep
    have e := conn d sep
    exact Exists.intro e.choose (And.intro e.choose_spec.1
      (And.intro e.choose_spec.2 (h _ e.choose_spec.1)))

variable (f : RingHom (Classes.{u, v, w} S F) NNReal)

/-- The price of a connected family bounds the target from above.
    The charge on the right includes every selected input exactly once. -/
theorem labelPrice_network (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (p : S -> Prop) (R : I -> S -> Prop) (s : Finset I) (hp : Exists p)
    (ne : forall i, Membership.mem s i -> Exists (R i)) (conn : ConnectsReaders p R s) :
    labelPrice f a p <= s.sum (fun i => labelPrice f a (R i)) := by
  have size : 1 < Fintype.card (ULift.{v} (Fin 2)) := by
    rw [Fintype.card_ulift, Fintype.card_fin]
    exact Nat.lt_succ_self _
  have h := (shared_network_iff F p R binaryZero.{v} s hp size ne).mpr conn
  have b := NNReal.coe_le_coe.mpr (hf h)
  rw [map_prod, NNReal.coe_prod] at b
  have pos (q : S -> Prop) (hq : Exists q) :
      0 < (f (ofTensor (shared F q binaryZero.{v})) : Real) := by
    have x := hf (one_le_shared F q hq.choose hq.choose_spec binaryZero.{v})
    rw [map_one] at x
    exact zero_lt_one.trans_le (NNReal.one_le_coe.mpr x)
  have k := Real.log_le_log (pos p hp) b
  rw [Real.log_prod (fun i hi => (pos (R i) (ne i hi)).ne')] at k
  have l := mul_le_mul_of_nonneg_left k (div_nonneg ha (Real.log_nonneg
    (by exact one_le_two : (1 : Real) <= 2)))
  rw [Finset.mul_sum] at l
  exact l

/-- In particular any family of wires connecting the readers, including
    a spanning tree or a tree with extra intermediate sites, suffices. -/
theorem labelPrice_le_wires (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (p : S -> Prop) (x y : I -> S) (s : Finset I) (hp : Exists p)
    (conn : ConnectsReaders p (fun i t => Or (t = x i) (t = y i)) s) :
    labelPrice f a p <= s.sum (fun i => wireDist f a (x i) (y i)) :=
  labelPrice_network f hf ha p _ s hp (fun i _ => Exists.intro (x i) (Or.inl rfl)) conn

end TensorGeometry.Classes

end
