/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelGeometry

/-!
# Transporting indices between placements

Each site gets exactly the tuple of indices assigned there. A wire
tests one moving index at the old site and copies it to the new site.
All other indices stay local. This gives the transport inequality in
Section 3 of Arithmetic tensor geometry, including repeated sites.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w t

variable {S : Type u} {I : Type t} {A : I -> Type v} {F : Type w}

/-- The local alphabet is a tuple over the fiber of the placement.
    An unoccupied site has a unique assignment. -/
abbrev Bundle (A : I -> Type v) (x : I -> S) (s : S) :=
  (i : Subtype (fun j => x j = s)) -> A i.val

/-- Grouping indices is a bijection even when the placement has collisions. -/
def bundleEquiv (A : I -> Type v) (x : I -> S) :
    Equiv ((i : I) -> A i) ((s : S) -> Bundle A x s) where
  toFun a _ j := a j.val
  invFun b i := b (x i) (Subtype.mk i rfl)
  left_inv _ := rfl
  right_inv b := by
    funext s j
    cases j with
    | mk i h => subst s; rfl

/-- Group all indices at their assigned sites, with no extra copies of entries. -/
def placed (T : Tensor F A) (x : I -> S) : Tensor F (Bundle A x) :=
  fun b => T ((bundleEquiv A x).symm b)

variable [Fintype S] [Field F]

open Classical in
private theorem act_wire {J : Type v} [Fintype J]
    {X Y : S -> Type v} [forall s, Fintype (X s)]
    (g : LocalMap F (fun s => Prod (X s) J) Y) (T : Tensor F X)
    (p : S -> Prop) (z : J) (y : (s : S) -> Y s) :
    act g (tensor T (shared F p z)) y =
      Finset.univ.sum (fun x : (s : S) -> X s =>
        Finset.univ.sum (fun j => kernel g y (fun s => (x s, if p s then j else z)) * T x)) := by
  calc
    _ = Finset.univ.sum (fun q : Prod ((s : S) -> X s) (S -> J) =>
        kernel g y (fun s => (q.1 s, q.2 s)) * (T q.1 * shared F p z q.2)) := by
      refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow S X (fun _ => J)) _ _ ?_
      intro q
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      simp only [shared, pushDiagonal, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp [mul_ite]

open Classical in
private def moveMap (F : Type w) [Field F] (A : I -> Type v) (x y : I -> S) (i : I) :
    LocalMap F (fun s => Prod (Bundle A x s) (ULift.{t} (A i))) (Bundle A y) :=
  fun s b v =>
    if And (forall j (h : x j = s) (k : y j = s),
        v.1 (Subtype.mk j h) = b (Subtype.mk j k))
      (And (forall h : x i = s, v.1 (Subtype.mk i h) = v.2.down)
        (forall h : y i = s, b (Subtype.mk i h) = v.2.down)) then 1 else 0

open Classical in
private theorem moveKernel (F : Type w) [Field F] (x y : I -> S) (i : I)
    (same : forall j, Not (j = i) -> x j = y j)
    (p : S -> Prop) (px : p (x i)) (py : p (y i))
    (a b : (j : I) -> A j) (z : ULift.{t} (A i)) (k : ULift.{t} (A i)) :
    kernel (moveMap F A x y i) (bundleEquiv A y b)
      (fun s => (bundleEquiv A x a s, if p s then k else z)) =
        if And (a = b) (k = ULift.up (b i)) then 1 else 0 := by
  let d := fun s => if p s then k else z
  let P := fun s => And (forall j, x j = s -> y j = s -> a j = b j)
    (And (x i = s -> a i = (d s).down) (y i = s -> b i = (d s).down))
  have eq : (forall s, P s) <-> And (a = b) (k = ULift.up (b i)) := by
    constructor
    case mp =>
      intro h
      have ax : a i = k.down := by simpa [d, px] using (h (x i)).2.1 rfl
      have byk : b i = k.down := by simpa [d, py] using (h (y i)).2.2 rfl
      refine And.intro (funext (fun j => ?_)) (by rw [byk])
      by_cases hj : j = i
      case pos => subst j; exact ax.trans byk.symm
      case neg => exact (h (x j)).1 j rfl (same j hj).symm
    case mpr =>
      intro h s
      unfold P d
      rw [h.1, h.2]
      exact And.intro (fun _ _ _ => rfl) (And.intro
        (fun e => by simp [e.symm, px]) (fun e => by simp [e.symm, py]))
  unfold kernel
  split
  case isTrue h =>
    refine Finset.prod_eq_one (fun s _ => ?_)
    unfold moveMap
    apply ite_eq_left
    exact eq.mpr h s
  case isFalse h =>
    have bad := Classical.not_forall.mp (mt eq.mp h)
    apply Finset.prod_eq_zero (Finset.mem_univ bad.choose)
    unfold moveMap
    apply ite_eq_right
    exact bad.choose_spec

variable [Fintype I] [forall i, Fintype (A i)]

open Classical in
/-- Contract one wire at the original site and keep its other endpoint.
    This holds also when the two endpoints coincide. -/
theorem Restricts.move_index (T : Tensor F A) (x y : I -> S) (i : I)
    (same : forall j, Not (j = i) -> x j = y j) (z : A i) :
    Restricts (placed T y) (tensor (placed T x)
      (shared F (fun s => Or (s = x i) (s = y i)) (ULift.up.{t} z))) := by
  refine Exists.intro (moveMap F A x y i) ?_
  funext u
  let b := (bundleEquiv A y).symm u
  have hb : bundleEquiv A y b = u := (bundleEquiv A y).apply_symm_apply _
  rw [<- hb, act_wire]
  rw [<- Equiv.sum_comp (bundleEquiv A x)]
  simp only [moveKernel F x y i same (fun s => Or (s = x i) (s = y i))
    (Or.inl rfl) (Or.inr rfl), placed, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single b (fun a _ ne => by
    apply Finset.sum_eq_zero
    intro k _
    rw [ite_eq_right (fun h => ne h.1), zero_mul]) (by simp)]
  simp

namespace Classes

open Classical in
/-- The class of a tensor at a placement. -/
def atSites (T : Tensor F A) (x : I -> S) : Classes.{u, max v t, w} S F :=
  ofTensor (placed T x)

open Classical in
/-- Nonzero tensors dominate the unit at every placement. -/
theorem one_le_atSites [Nonempty S] (T : Tensor F A) (x : I -> S)
    (hne : Not (T = 0)) : 1 <= atSites T x := by
  have w : Exists fun a => Not (T a = 0) := by
    apply Classical.byContradiction
    intro neg
    exact hne (funext (fun a => Classical.byContradiction
      (fun ha => neg (Exists.intro a ha))))
  have h : IsUnit (placed T x (bundleEquiv A x w.choose)) := by
    rw [placed, Equiv.symm_apply_apply]
    exact isUnit_iff_ne_zero.mpr w.choose_spec
  exact Restricts.unitOfEntry (Classical.arbitrary S) _ h

open Classical in
/-- A single restriction implements every requested move. Each wire
    appears once in the product, even if several endpoints coincide. -/
theorem transport_restriction (T : Tensor F A) (x y : I -> S) (z : (i : I) -> A i) :
    atSites T y <= atSites T x * Finset.univ.prod (fun i =>
      ofTensor (shared F (fun s => Or (s = x i) (s = y i)) (ULift.up.{t} (z i)))) := by
  let wire := fun i (b : S) =>
    ofTensor (shared F (fun s => Or (s = x i) (s = b)) (ULift.up.{t} (z i)))
  suffices h : forall t : Finset I, forall u : I -> S,
      (forall i, Not (Membership.mem t i) -> x i = u i) ->
      atSites T u <= atSites T x * t.prod (fun i => wire i (u i)) from
    h Finset.univ y (fun i hi => False.elim (hi (Finset.mem_univ i)))
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro u hu
    have e : x = u := funext (fun i => hu i (Finset.notMem_empty _))
    rw [Finset.prod_empty, mul_one, e]
  | @insert i t hi ih =>
    intro u hu
    let v := fun j => if j = i then x i else u j
    have vi : v i = x i := ite_eq_left rfl
    have same (j) (ne : Not (j = i)) : v j = u j := ite_eq_right ne
    have first := ih v (by
      intro j hj
      by_cases ne : j = i
      case pos => subst j; exact vi.symm
      case neg => rw [same _ ne]; exact hu j (by simp [ne, hj]))
    have eq : t.prod (fun j => wire j (v j)) = t.prod (fun j => wire j (u j)) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      rw [same j (fun h => hi (by rw [<- h]; exact hj))]
    rw [eq] at first
    have step : atSites T u <= atSites T v * ofTensor (shared F
        (fun s => Or (s = v i) (s = u i)) (ULift.up.{t} (z i))) :=
      Restricts.move_index T v u i same (z i)
    rw [vi] at step
    rw [Finset.prod_insert hi, mul_comm (wire i (u i)), <- mul_assoc]
    exact step.trans (mulMono first le_rfl)

variable [Nonempty S] (f : RingHom (Classes.{u, max v t, w} S F) NNReal)

private theorem price_move (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (hne : Not (T = 0)) (x y : I -> S) :
    bitPrice f a (atSites T y) <= bitPrice f a (atSites T x) +
      Finset.univ.sum (fun i => wireDist f a (x i) (y i) *
        (Real.log (Fintype.card (A i)) / Real.log 2)) := by
  classical
  have w : Exists fun z => Not (T z = 0) := by
    apply Classical.byContradiction
    intro neg
    exact hne (funext (fun z => Classical.byContradiction
      (fun hz => neg (Exists.intro z hz))))
  let z := w.choose
  let R := fun i s => Or (s = x i) (s = y i)
  let wire := fun i => ofTensor (shared F (R i) (ULift.up.{t} (z i)))
  have pos (u : I -> S) : 0 < (f (atSites T u) : Real) := by
    have t := hf (one_le_atSites T u hne)
    rw [map_one] at t
    exact zero_lt_one.trans_le (NNReal.one_le_coe.mpr t)
  have good (i : I) : 0 < (f (wire i) : Real) := by
    have t := hf (one_le_shared F (R i) (x i) (Or.inl rfl) (ULift.up.{t} (z i)))
    rw [map_one] at t
    exact zero_lt_one.trans_le (NNReal.one_le_coe.mpr t)
  have h : atSites T y <= atSites T x * Finset.univ.prod wire :=
    transport_restriction T x y z
  have e := NNReal.coe_le_coe.mpr (hf h)
  rw [map_mul, map_prod, NNReal.coe_mul, NNReal.coe_prod] at e
  have k := Real.log_le_log (pos y) e
  rw [Real.log_mul (pos x).ne' (Finset.prod_ne_zero_iff.mpr (fun i _ => (good i).ne')),
    Real.log_prod (fun i _ => (good i).ne')] at k
  have b := mul_le_mul_of_nonneg_left k (div_nonneg ha (Real.log_nonneg one_le_two))
  rw [mul_add, Finset.mul_sum] at b
  refine b.trans_eq (congrArg (fun r => bitPrice f a (atSites T x) + r)
    (Finset.sum_congr rfl ?_))
  intro i _
  have t := bitPrice_shared f hf a (R i) (x i) (Or.inl rfl) (ULift.up.{t} (z i))
  rw [Fintype.card_ulift] at t
  exact t

/-- The two-sided price transport bound from Section 3. One spectral
    point values both placements and all of the wires. -/
theorem price_transport (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (hne : Not (T = 0)) (x y : I -> S) :
    |bitPrice f a (atSites T x) - bitPrice f a (atSites T y)| <=
      Finset.univ.sum (fun i => wireDist f a (x i) (y i) *
        (Real.log (Fintype.card (A i)) / Real.log 2)) := by
  have step := price_move f hf ha T hne y x
  have sym (i : I) : wireDist f a (y i) (x i) = wireDist f a (x i) (y i) :=
    (wirePseudoMetric f hf ha).dist_comm _ _
  simp only [sym] at step
  rw [abs_sub_le_iff]
  constructor
  case left => rw [sub_le_iff_le_add, add_comm]; exact step
  case right => rw [sub_le_iff_le_add, add_comm]; exact price_move f hf ha T hne x y

/-- Identification of points at distance zero preserves every nonzero
    placed tensor value, with no condition on coinciding indices. -/
theorem bitPrice_eq_of_zero_dist (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (hne : Not (T = 0)) (x y : I -> S)
    (hz : forall i, wireDist f a (x i) (y i) = 0) :
    bitPrice f a (atSites T x) = bitPrice f a (atSites T y) := by
  have b := price_transport f hf ha T hne x y
  simpa only [hz, zero_mul, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] using b

variable {J : Type v} [Fintype J]

open Classical in
omit [Nonempty S] in
/-- Grouping a diagonal gives exactly one shared label on the occupied
    sites. A repeated placement contributes no additional copies. -/
theorem atSites_diagonal (F : Type w) [Field F] (x : I -> S) (z : J) :
    atSites (diagonal I F J) x =
      ofTensor (shared F (Set.range x) (ULift.up.{t} z)) := by
  let sendAll : (s : S) -> ULift.{t} J -> Bundle (fun _ => J) x s :=
    fun _ k _ => k.down
  let pick : (s : S) -> Bundle (fun _ => J) x s -> ULift.{t} J :=
    fun s b => if h : Membership.mem (Set.range x) s then
      ULift.up (b (Subtype.mk h.choose h.choose_spec)) else ULift.up z
  have eq : placed (diagonal I F J) x =
      push sendAll (diagonal S F (ULift.{t} J)) := by
    funext b
    rw [placed, pushDiagonal, diagonal]
    refine Fintype.sum_equiv (Equiv.ulift.{t}).symm _ _ ?_
    intro j
    have e : (fun _ : I => j) = (bundleEquiv (fun _ => J) x).symm b <->
        (fun s => sendAll s ((Equiv.ulift.{t}).symm j)) = b :=
      (bundleEquiv (fun _ => J) x).eq_symm_apply
    simp only [e]
    split <;> rfl
  unfold atSites
  rw [eq]
  apply le_antisymm
  case a =>
    refine Exists.intro (send F sendAll) ?_
    change push sendAll (shared F (Set.range x) (ULift.up.{t} z)) =
      push sendAll (diagonal S F (ULift.{t} J))
    unfold shared
    rw [pushPush]
    congr 1
    funext s j i
    have yes : Set.range x s := Exists.intro i.val i.property
    rw [ite_eq_left yes]
  case a =>
    refine Exists.intro (send F pick) ?_
    change push pick (push sendAll (diagonal S F (ULift.{t} J))) =
      shared F (Set.range x) (ULift.up.{t} z)
    unfold shared
    rw [pushPush]
    congr 1
    funext s j
    unfold pick
    split
    case isTrue h =>
      rw [ite_eq_left (show Set.range x s from h)]
    case isFalse h =>
      rw [ite_eq_right (show Not (Set.range x s) from h)]

omit [Nonempty S] in
/-- The movement charge is attained by splitting a two-index diagonal
    initially placed at x. The fixed index stays at x, the other goes to y. -/
theorem diagonal_move_price (g : RingHom (Classes.{u, v, w} S F) NNReal)
    (hg : Monotone g) (a : Real) (x y : S) (z : J) :
    bitPrice g a (atSites (diagonal Bool F J) (fun b => cond b y x)) -
      bitPrice g a (atSites (diagonal Bool F J) (fun _ => x)) =
    wireDist g a x y * (Real.log (Fintype.card J) / Real.log 2) := by
  have pair : Set.range (fun b => cond b y x) = (fun s => Or (s = x) (s = y)) := by
    funext s
    apply propext
    constructor
    case mp =>
      intro h
      have t := h.choose_spec
      cases e : h.choose
      case false => rw [e] at t; exact Or.inl t.symm
      case true => rw [e] at t; exact Or.inr t.symm
    case mpr =>
      intro h
      exact Or.elim h (fun e => Exists.intro false e.symm) (fun e => Exists.intro true e.symm)
  have single : Set.range (fun _ : Bool => x) = (fun s => s = x) := by
    funext s
    exact propext (Iff.intro (fun h => h.choose_spec.symm) (fun h => Exists.intro true h.symm))
  rw [atSites_diagonal F _ z, atSites_diagonal F _ z, pair, single, shared_single]
  have zero : bitPrice g a 1 = 0 := by
    rw [bitPrice, map_one, NNReal.coe_one, Real.log_one, mul_zero]
  rw [zero, sub_zero]
  have k := bitPrice_shared g hg a (fun s => Or (s = x) (s = y)) x (Or.inl rfl)
    (ULift.up.{0} z)
  rw [Fintype.card_ulift] at k
  exact k

end Classes

end TensorGeometry

end
