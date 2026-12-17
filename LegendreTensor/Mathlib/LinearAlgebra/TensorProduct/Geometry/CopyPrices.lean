/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CopyRestriction
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelHull

/-!
# Marginal prices and submodularity for intersecting sets

The common-label comparison in Proposition 5.2 of Euclidean geometry
in the asymptotic spectrum of tensors bounds the price of copying to a
new site. Specializing it to a shared label and adding sites one at a
time recovers the full intersection term.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {S : Type u} [Fintype S] {Q : Type v} [Fintype Q] {F : Type w} [Field F]

private theorem agree (p : S -> Prop) (e : Q) (o : S) (ho : p o)
    (x : S -> Q) (hx : Not (shared F p e x = 0)) (i : S) (hi : p i) : x i = x o := by
  classical
  by_contra hn
  apply hx
  rw [shared, pushDiagonal]
  apply Finset.sum_eq_zero
  intro j _
  split
  next h =>
    apply False.elim
    apply hn
    rw [<- h]
    simp [ho, hi]
  next => rfl

/-- Copying the symbol of a shared label to a new reader recovers
    the larger shared label by a restriction. -/
theorem Restricts.shared_append [DecidableEq S] (p : S -> Prop) (e : Q)
    (o z : S) (ho : p o) (hz : Not (p z)) :
    Restricts (shared F (fun i => i = z \/ p i) e)
      (appendCopy (shared F p e) (fun _ j => j) o z e) := by
  classical
  let b := fun (i : S) (j : Q) => (if i = z then e else j, if i = z then j else e)
  have ne : Not (o = z) := by intro h; subst o; exact hz ho
  refine Exists.intro (fun i y x => (1 : F) *
    identity F (fun _ : S => Prod Q Q) i (b i y) x) ?_
  funext y
  rw [actPull _ b (fun _ _ => 1), Finset.prod_const_one, one_mul]
  unfold appendCopy
  simp only [shared, pushDiagonal]
  split
  next yes =>
    have yo : y z = y o := by simpa [b, ne] using yes z
    apply Finset.sum_congr rfl
    intro j _
    apply if_congr _ rfl rfl
    constructor
    case mp =>
      intro h
      have hj : j = y o := by simpa [b, ne, ho] using congrFun h o
      funext i
      by_cases t : i = z
      next => subst i; simp [hj, yo]
      next => simpa [t, b] using congrFun h i
    case mpr =>
      intro h
      funext i
      by_cases t : i = z
      next => subst i; simp [b, hz]
      next => simpa [t, b] using congrFun h i
  next no =>
    symm
    apply Finset.sum_eq_zero
    intro j _
    split
    next h =>
      apply False.elim
      apply no
      intro i
      rw [<- h]
      by_cases t : i = z <;> simp [b, ho, ne, t]
    next => rfl

namespace Classes

variable (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f)
include hf

private theorem label_pos (p : S -> Prop) (o : S) (ho : p o) (e : Q) :
    0 < f (ofTensor (shared F p e)) := by
  have k := hf (one_le_shared F p o ho e)
  rw [map_one] at k
  exact zero_lt_one.trans_le k

/-- The cost of one more reader decreases as the old set grows,
    in multiplicative form. The smaller set must contain a reader. -/
theorem shared_step (p q : S -> Prop) (o z : S) (ho : q o)
    (sub : forall i, q i -> p i) (hz : Not (p z)) (e : Q) :
    f (ofTensor (shared F (fun i => i = z \/ p i) e)) * f (ofTensor (shared F q e)) <=
      f (ofTensor (shared F p e)) * f (ofTensor (shared F (fun i => i = z \/ q i) e)) := by
  classical
  let R := Finset.univ.filter q
  have mem (i : S) : Membership.mem R i <-> q i := by simp [R]
  have ne : Not (z = o) := by intro h; subst z; exact hz (sub o ho)
  have out : Not (Membership.mem R z) := fun h => hz (sub z ((mem z).mp h))
  have big := sub o ho
  have k := CopyWeight.copy_marginal o z R (fun _ j => j) (shared F p e) f hf e ne out
    (fun x hx i hi => agree p e o big x hx i (sub i ((mem i).mp hi)))
  have eq (i : S) : i = o \/ Membership.mem R i <-> q i :=
    Iff.intro (fun h => h.elim (fun t => by rw [t]; exact ho) (mem i).mp)
      (fun h => Or.inr ((mem i).mpr h))
  simp only [eq] at k
  refine le_trans (mul_le_mul_of_nonneg_right (hf ?_) zero_le) k
  exact Restricts.shared_append p e o z big hz

private theorem add_set (p q : S -> Prop) (o : S) (ho : q o)
    (sub : forall i, q i -> p i) (e : Q) (t : Finset S)
    (out : forall i, Membership.mem t i -> Not (p i)) :
    f (ofTensor (shared F (fun i => Membership.mem t i \/ p i) e)) *
      f (ofTensor (shared F q e)) <=
    f (ofTensor (shared F p e)) *
      f (ofTensor (shared F (fun i => Membership.mem t i \/ q i) e)) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert z t fresh ih =>
    have old := ih (fun i hi => out i (Finset.mem_insert_of_mem hi))
    let P := fun i => Membership.mem t i \/ p i
    let D := fun i => Membership.mem t i \/ q i
    have big (i : S) (h : D i) : P i := h.imp_right (sub i)
    have new : Not (P z) := fun h => h.elim fresh (out z (Finset.mem_insert_self _ _))
    have one := shared_step f hf P D o z (Or.inr ho) big new e
    simp only [Finset.mem_insert, or_assoc]
    apply le_of_mul_le_mul_right _ (label_pos f hf D o (Or.inr ho) e)
    rw [mul_right_comm]
    refine le_trans (mul_le_mul_of_nonneg_right one zero_le) ?_
    rw [mul_right_comm, mul_right_comm (f (ofTensor (shared F p e)))]
    exact mul_le_mul_of_nonneg_right old zero_le

/-- The intersection factor survives the whole comparison, including
    when the sets coincide. The result is uniform over label widths. -/
theorem shared_submodular (p q : S -> Prop) (o : S) (hp : p o) (hq : q o) (e : Q) :
    f (ofTensor (shared F (fun i => p i \/ q i) e)) *
      f (ofTensor (shared F (fun i => p i /\ q i) e)) <=
    f (ofTensor (shared F p e)) * f (ofTensor (shared F q e)) := by
  classical
  let t := Finset.univ.filter (fun i => q i /\ Not (p i))
  have mem (i) : Membership.mem t i <-> q i /\ Not (p i) := by simp [t]
  have k := add_set f hf p (fun i => p i /\ q i) o (And.intro hp hq)
    (fun _ h => h.1) e t (fun i hi => ((mem i).mp hi).2)
  have big (i) : Membership.mem t i \/ p i <-> p i \/ q i := by rw [mem]; grind
  have small (i) : Membership.mem t i \/ (p i /\ q i) <-> q i := by rw [mem]; grind
  simpa only [big, small] using k

omit hf in
private theorem price_product {a : Real} (ha : 0 <= a) (x y u v : Classes.{u, v, w} S F)
    (hx : 0 < f x) (hy : 0 < f y) (h : f x * f y <= f u * f v) :
    bitPrice f a x + bitPrice f a y <= bitPrice f a u + bitPrice f a v := by
  have lhs := mul_pos (NNReal.coe_pos.mpr hx) (NNReal.coe_pos.mpr hy)
  have h' := NNReal.coe_le_coe.mpr h
  rw [NNReal.coe_mul, NNReal.coe_mul] at h'
  have nn := (lhs.trans_le h').ne'
  have ne := mul_ne_zero_iff.mp nn
  have k := Real.log_le_log lhs h'
  rw [Real.log_mul (NNReal.coe_pos.mpr hx).ne' (NNReal.coe_pos.mpr hy).ne',
    Real.log_mul ne.1 ne.2] at k
  unfold bitPrice
  rw [<- mul_add, <- mul_add]
  exact mul_le_mul_of_nonneg_left k (div_nonneg ha (Real.log_nonneg (by linarith)))

/-- Prices are submodular on intersecting sets of readers. The scale
    is nonnegative and may be zero. -/
theorem labelPrice_submodular {a : Real} (ha : 0 <= a) (p q : S -> Prop)
    (o : S) (hp : p o) (hq : q o) :
    labelPrice f a (fun i => p i \/ q i) + labelPrice f a (fun i => p i /\ q i) <=
      labelPrice f a p + labelPrice f a q := by
  exact price_product f ha _ _ _ _
    (label_pos f hf _ o (Or.inl hp) binaryZero.{v})
    (label_pos f hf _ o (And.intro hp hq) binaryZero.{v})
    (shared_submodular f hf p q o hp hq binaryZero.{v})

/-- Logarithmic copying bound for a nonzero tensor with a common label.
    This charges only the difference in the two binary label prices,
    multiplied by the base-two logarithm of the alphabet size. -/
theorem bitPrice_appendCopy [DecidableEq S] {X : S -> Type v} [forall i, Fintype (X i)]
    {a : Real} (ha : 0 <= a) (o z : S) (R : Finset S) (read : forall i, X i -> Q)
    (T : Tensor F X) (e : Q) (hz : Not (z = o)) (hz' : Not (Membership.mem R z))
    (common : forall x : (i : S) -> X i, Not (T x = 0) ->
      forall i, Membership.mem R i -> read i (x i) = read o (x o))
    (x : (i : S) -> X i) (hx : Not (T x = 0)) :
    bitPrice f a (ofTensor (appendCopy T read o z e)) <= bitPrice f a (ofTensor T) +
      (labelPrice f a (fun i => i = z \/ i = o \/ Membership.mem R i) -
        labelPrice f a (fun i => i = o \/ Membership.mem R i)) *
        (Real.log (Fintype.card Q) / Real.log 2) := by
  let y := fun i => (x i, if i = z then read o (x o) else e)
  have h : appendCopy T read o z e y = T x := by
    unfold appendCopy
    rw [ite_eq_left (fun _ => rfl)]
  have k : 1 <= ofTensor (appendCopy T read o z e) :=
    Restricts.unitOfEntry (T := appendCopy T read o z e) o y
      (by rw [h]; exact isUnit_iff_ne_zero.mpr hx)
  have positive := hf k
  rw [map_one] at positive
  have q := price_product f ha _ _ _ _ (zero_lt_one.trans_le positive)
    (label_pos f hf (fun i => i = o \/ Membership.mem R i) o (Or.inl rfl) e)
    (CopyWeight.copy_marginal o z R read T f hf e hz hz' common)
  rw [bitPrice_shared f hf a _ o (Or.inl rfl) e,
    bitPrice_shared f hf a _ o (Or.inr (Or.inl rfl)) e] at q
  rw [sub_mul, <- add_sub_assoc]
  exact le_sub_iff_add_le.mpr q

omit hf

section Readers

variable {X : Type u} [MetricSpace X] {a : Subtype (@IsSiteSet X) -> Real}
    {P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal}
    (L : Type v) [Fintype L] [Nonempty L]

private theorem reader_in (H : IsSpectralSystem a P) (r : Finset X) (hr : r.Nonempty)
    (s : Subtype (@IsSiteSet X)) (sub : r <= s.val) :
    readerCost a P L r = labelPrice (P s) (a s) (fun i => Membership.mem r i.val) *
      (Real.log (Fintype.card (ULift.{u} L)) / Real.log 2) := by
  let : Nonempty r := hr.to_subtype
  let m := fun i : r => (Subtype.mk i.val (Finset.mem_of_subset sub i.property) : s.val)
  have e : Set.range m = fun i : s.val => Membership.mem r i.val := by
    funext j
    apply propext
    constructor
    case mp =>
      intro h
      rw [<- h.choose_spec]
      exact h.choose.property
    case mpr =>
      intro h
      exact Exists.intro (Subtype.mk j.val h) (Subtype.ext rfl)
  let z := Classical.arbitrary L
  let i : r := Classical.arbitrary r
  have hi : Set.range m (m i) := Exists.intro i rfl
  rw [readerCost, ite_eq_left hr, H.value_at _ _ s m (fun _ => rfl),
    atSites_diagonal F m z, bitPrice_shared (P s) (H.2.1 s) _ _ _ hi (ULift.up.{u} z), e]

variable [DecidableEq X]

/-- Every finite set in the comparison is evaluated on the same
    covering sites, including when one operand is a singleton. -/
theorem IsSpectralSystem.reader_submodular (H : IsSpectralSystem a P)
    (s t : Finset X) (hit : (Inter.inter s t).Nonempty) :
    readerCost a P L (Union.union s t) + readerCost a P L (Inter.inter s t) <=
      readerCost a P L s + readerCost a P L t := by
  by_cases h : Nontrivial X
  case neg =>
    have z (r : Finset X) : readerCost a P L r = 0 := by
      unfold readerCost
      split
      next => exact spaceValue_trivial h _ _
      next => rfl
    simp only [z, le_refl]
  let : Nontrivial X := h
  let U := Union.union s t
  have b := exists_site_cover (fun i : U => i.val)
  let w := b.choose
  have sub : Union.union s t <= w.val := by
    intro x hx
    let i : U := Subtype.mk x hx
    have val : (b.choose_spec.choose i).val = x := b.choose_spec.choose_spec i
    rw [<- val]
    exact (b.choose_spec.choose i).property
  have hs : s <= w.val := le_trans Finset.subset_union_left sub
  have ht : t <= w.val := le_trans Finset.subset_union_right sub
  have h0 := Finset.mem_inter.mp hit.choose_spec
  have hu : (Union.union s t).Nonempty :=
    Exists.intro _ (Finset.mem_union.mpr (Or.inl h0.1))
  let i : w.val := Subtype.mk hit.choose (Finset.mem_of_subset hs h0.1)
  have k := labelPrice_submodular (P w) (H.2.1 w) (H.1 w).le
    (fun i => Membership.mem s i.val) (fun i => Membership.mem t i.val) i h0.1 h0.2
  rw [reader_in L H _ hu w sub, reader_in L H _ hit w (le_trans Finset.inter_subset_left hs),
    reader_in L H s (Exists.intro _ h0.1) w hs, reader_in L H t (Exists.intro _ h0.2) w ht,
    <- add_mul, <- add_mul]
  simp only [Finset.mem_union, Finset.mem_inter]
  have pos : (1 : Real) <= Fintype.card (ULift.{u} L) := by
    exact_mod_cast (show 1 <= Fintype.card (ULift.{u} L) from Fintype.card_pos)
  exact mul_le_mul_of_nonneg_right k (div_nonneg (Real.log_nonneg pos) (Real.log_pos one_lt_two).le)

/-- A free auxiliary reader set bounds the price of any further
    additions. In particular the auxiliary readers need not already
    belong to the original set. -/
theorem IsSpectralSystem.reader_increment_le (H : IsSpectralSystem a P)
    {s t : Finset X} (hs : s.Nonempty) (ht : t.Nonempty)
    (free : readerCost a P L (Union.union t s) = readerCost a P L s) (u : Finset X) :
    readerCost a P L (Union.union u s) - readerCost a P L s <=
      readerCost a P L (Union.union u t) - readerCost a P L t := by
  let A := Union.union t s
  let B := Union.union u t
  have left : Union.union u s <= Union.union A B := by
    intro i hi
    rcases Finset.mem_union.mp hi with hu | hx
    next => exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hu)))
    next => exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx)))
  have right : t <= Inter.inter A B := by
    intro i hi
    exact Finset.mem_inter.mpr (And.intro (Finset.mem_union.mpr (Or.inl hi))
      (Finset.mem_union.mpr (Or.inr hi)))
  have hu : (Union.union u s).Nonempty :=
    Exists.intro _ (Finset.mem_union.mpr (Or.inr hs.choose_spec))
  have hit : (Inter.inter A B).Nonempty :=
    Exists.intro _ (Finset.mem_of_subset right ht.choose_spec)
  have k := (add_le_add (H.reader_mono L hu left) (H.reader_mono L ht right)).trans
    (H.reader_submodular L A B hit)
  unfold A B at k
  rw [free] at k
  linarith only [k]

/-- Any finite set in the occupied convex hull may price an entire
    batch of new readers, with the auxiliary cost subtracted. -/
theorem IsSpectralSystem.hull_increment_le {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace Real Y] (H : IsSpectralSystem a P)
    {s t : Finset X} (hs : s.Nonempty) (ht : t.Nonempty)
    (g : Y -> X) {D V : Set Y} (hd : Convex Real D)
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)
    (sub : Set.Subset V D) (fixed : forall x, V x -> Membership.mem s (g x))
    (inside : forall p, Membership.mem t p -> Exists fun y => And (convexHull Real V y) (g y = p))
    (u : Finset X) :
    readerCost a P L (Union.union u s) - readerCost a P L s <=
      readerCost a P L (Union.union u t) - readerCost a P L t :=
  H.reader_increment_le L hs ht (H.union_hull L hs g hd iso sub fixed t inside) u

end Readers

end Classes

end TensorGeometry

end
