/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MetricDescent

/-!
# Finite output prices

Trivial slots may be inserted at arbitrary sites and scalars carry no
price unless zero. The prices of ordinary sums are bounded using all
individual prices at the occupied scale. Embedded disjoint blocks
attain the bound for arbitrary tensor classes.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w t

variable {I J : Type t} {K : Type u} {F : Type w} {A : I -> Type v}

/-- Insert any family of one-dimensional tensor factors. -/
def padSlots (J : Type t) (T : Tensor F A) :
    Tensor F (Sum.elim A (fun _ : J => PUnit.{v+1})) :=
  fun b => T (fun i => b (Sum.inl i))

/-- Remove the extra singleton coordinates in a single grouped alphabet. -/
def unpadBundle (A : I -> Type v) (x : I -> K) (y : J -> K) (k : K) :
    Equiv (Bundle (Sum.elim A (fun _ : J => PUnit.{v+1})) (Sum.elim x y) k)
      (Bundle A x k) where
  toFun b i := b (Subtype.mk (Sum.inl i.val) i.property)
  invFun b j := by
    cases j with
    | mk j h =>
      cases j with
      | inl i => exact b (Subtype.mk i h)
      | inr _ => exact PUnit.unit
  left_inv b := by
    funext j
    cases j with
    | mk j h =>
      cases j with
      | inl _ => rfl
      | inr _ => exact @Subsingleton.elim PUnit.{v+1} _ _ _
  right_inv _ := rfl

/-- Even a tensor with no original indices is zero exactly when
    its extension by singleton slots is zero. -/
theorem padSlots_zero_iff [Zero F] (J : Type t) (T : Tensor F A) :
    padSlots J T = 0 <-> T = 0 := by
  constructor
  case mp =>
    intro h
    funext b
    let c : (i : Sum I J) -> Sum.elim A (fun _ => PUnit.{v+1}) i :=
      fun i => match i with
        | Sum.inl j => b j
        | Sum.inr _ => PUnit.unit
    exact congrFun h c
  case mpr =>
    intro h
    rw [h]
    rfl

namespace Classes

variable [Fintype I] [Fintype J] [Fintype K] [Field F] [forall i, Fintype (A i)]

private theorem same_tensor {X Y : K -> Type v} [forall k, Fintype (X k)]
    [forall k, Fintype (Y k)] (T : Tensor F X) (U : Tensor F Y)
    (e : (k : K) -> Equiv (X k) (Y k)) (h : forall x, T x = U (fun k => e k (x k))) :
    ofTensor T = ofTensor U :=
  ofEquiv (A := { alphabet := X, coeff := T }) (B := { alphabet := Y, coeff := U }) e h

section Padding

variable [forall i : Sum I J, Fintype (Sum.elim A (fun _ => PUnit.{v+1}) i)]

open Classical in
/-- Adding trivial slots at arbitrary sites does not change the class. -/
theorem atSites_pad (T : Tensor F A) (x : I -> K) (y : J -> K) :
    atSites (padSlots J T) (Sum.elim x y) = atSites T x := by
  let : DecidableEq (Sum I J) := fun i j => Classical.propDecidable (i = j)
  unfold atSites
  refine same_tensor _ _ (unpadBundle A x y) ?_
  exact fun _ => rfl

variable (f : RingHom (Classes.{u, max v t, w} K F) NNReal)

/-- Extension by trivial slots preserves all prices, including bottom. -/
theorem placedPrice_pad (a : Real) (T : Tensor F A) (x : I -> K) (y : J -> K) :
    placedPrice f a (Sum.elim x y) (padSlots J T) = placedPrice f a x T := by
  rw [placedPrice, placedPrice, atSites_pad]
  by_cases h : T = 0
  case pos => rw [ite_eq_left ((padSlots_zero_iff J T).mpr h), ite_eq_left h]
  case neg => rw [ite_eq_right (mt (padSlots_zero_iff J T).mp h), ite_eq_right h]

end Padding

variable (f : RingHom (Classes.{u, max v t, w} K F) NNReal)

/-- An arbitrary list supported at one point has zero price if nonzero. -/
theorem placedPrice_single (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (k : K) (T : Tensor F A) (ht : Not (T = 0)) :
    placedPrice f a (fun _ => k) T = (0 : Real) := by
  let y : PUnit.{t+1} -> K := fun _ => k
  have eq : Set.range y = (fun s => s = k) :=
    funext (fun _ => propext (Iff.intro (fun h => h.choose_spec.symm)
      (fun h => Exists.intro PUnit.unit h.symm)))
  exact placedPrice_comp_zero (y := y) hf ha (by rw [eq, labelPrice_single])
    (fun _ => PUnit.unit) T ht

/-- A scalar with no indices can be placed anywhere. -/
theorem placedPrice_scalar [Nonempty K] [IsEmpty I] (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (x : I -> K) (T : Tensor F A) (ht : Not (T = 0)) : placedPrice f a x T = (0 : Real) := by
  have e : x = fun _ => Classical.arbitrary K := funext (fun i => isEmptyElim i)
  rw [e, placedPrice_single f hf ha _ T ht]

/-- Exponentiate a price at positive scale d, giving zero mass to bottom. -/
def priceMass (d : Real) : WithBot Real -> NNReal :=
  WithBot.recBotCoe 0 (fun p => NNReal.mk (Real.exp (p / (d / Real.log 2))) (Real.exp_pos _).le)

open Classical in
/-- Recover the price from its mass, including the zero case. -/
def massPrice (d : Real) (b : NNReal) : WithBot Real :=
  if b = 0 then Bot.bot else ((d / Real.log 2 * Real.log (b : Real) : Real) : WithBot Real)

private theorem logTwoPos : 0 < Real.log 2 :=
  Real.log_pos (show (1 : Real) < 2 from one_lt_two)

/-- A positive scale makes the conversion to mass reversible. -/
theorem massPrice_priceMass {d : Real} (hd : 0 < d) (p : WithBot Real) :
    massPrice d (priceMass d p) = p := by
  induction p using WithBot.recBotCoe with
  | bot =>
    have z : priceMass d Bot.bot = 0 := rfl
    rw [z, massPrice, ite_eq_left rfl]
  | coe p =>
    have ge : 0 < priceMass d p := NNReal.coe_pos.mp (Real.exp_pos _)
    have eq : (priceMass d p : Real) = Real.exp (p / (d / Real.log 2)) := rfl
    rw [massPrice, ite_eq_right ge.ne', eq, Real.log_exp, mul_comm,
      <- (div_eq_iff (div_pos hd logTwoPos).ne').mp rfl]

/-- The log conversion is monotone, with zero mass strictly below all
    nonzero terms. -/
theorem massPrice_mono {d : Real} (hd : 0 < d) : Monotone (massPrice d) := by
  intro b c le
  by_cases z : b = 0
  case pos => rw [massPrice, ite_eq_left z]; exact bot_le
  case neg =>
    have lo : 0 < b := lt_of_le_of_ne bot_le (Ne.symm z)
    rw [massPrice, massPrice, ite_eq_right z, ite_eq_right (lo.trans_le le).ne']
    exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log
      (NNReal.coe_pos.mpr lo) (NNReal.coe_le_coe.mpr le)) (div_pos hd logTwoPos).le)

private theorem priceMass_log {d : Real} (hd : 0 < d) {b : NNReal} (hb : 0 < b) :
    priceMass d (d / Real.log 2 * Real.log (b : Real) : Real) = b := by
  apply NNReal.eq
  change Real.exp (d / Real.log 2 * Real.log (b : Real) / (d / Real.log 2)) = (b : Real)
  have e : d / Real.log 2 * Real.log (b : Real) / (d / Real.log 2) = Real.log (b : Real) :=
    (div_eq_iff (div_pos hd logTwoPos).ne').mpr (mul_comm _ _)
  rw [e, Real.exp_log (NNReal.coe_pos.mpr hb)]

variable [Nonempty I]

/-- The mass at the scale of the occupied sites is one common spectral
    evaluation on the index list. The same point works for all alphabets. -/
theorem exists_priceMass (hf : Monotone f) {a : Real} (ha : 0 < a) (x : I -> K)
    (pos : 0 < labelPrice f a (Set.range x)) :
    Exists fun g : RingHom (Classes.{t, v, w} I F) NNReal =>
      And (Monotone g) (forall (B : I -> Type v) [forall i, Fintype (B i)] (T : Tensor F B),
        priceMass (labelPrice f a (Set.range x)) (placedPrice f a x T) = g (ofTensor T)) := by
  have e := exists_regroup_spectrum.{u, v, w, t} f x hf ha pos
  refine Exists.intro e.choose (And.intro e.choose_spec.1 ?_)
  intro B _ T
  by_cases z : T = 0
  case pos =>
    have eq : ofTensor T = 0 := ofRep_zero _ (fun b => congrFun z b)
    rw [placedPrice, ite_eq_left z, eq, map_zero]
    rfl
  case neg =>
    let i := Classical.arbitrary I
    let : Nonempty K := Nonempty.intro (x i)
    have lo := hf (one_le_atSites T x z)
    rw [map_one] at lo
    have nz : Not (ofTensor T = 0) := by
      intro bad
      change 1 <= placedValue f x (ofTensor T) at lo
      rw [bad, map_zero] at lo
      exact zero_lt_one.not_ge lo
    have ge := e.choose_spec.1 (one_le_of_ne_zero nz)
    rw [map_one] at ge
    rw [placedPrice, ite_eq_right z]
    change priceMass _ (bitPrice f a (regroup x (ofTensor T)) : Real) = _
    rw [e.choose_spec.2 _ nz]
    exact priceMass_log pos (zero_lt_one.trans_le ge)

/-- The sharp bound for unequal summands, including empty sums and
    exact cancellation. The scale is the price of the output label. -/
theorem placedPrice_sum_mass (hf : Monotone f) {a : Real} (ha : 0 < a) (x : I -> K)
    (pos : 0 < labelPrice f a (Set.range x)) {L : Type*} (s : Finset L)
    (T : L -> Tensor F A) :
    let d := labelPrice f a (Set.range x)
    placedPrice f a x (s.sum T) <=
      massPrice d (s.sum fun j => priceMass d (placedPrice f a x (T j))) := by
  intro d
  have e := exists_priceMass.{u, v, w, t} f hf ha x pos
  rw [<- massPrice_priceMass pos (placedPrice f a x (s.sum T))]
  apply massPrice_mono pos
  have h := e.choose_spec.1 (ofTensor_sum_le s T)
  rw [map_sum] at h
  rw [e.choose_spec.2 A (s.sum T)]
  refine h.trans_eq (Finset.sum_congr rfl ?_)
  exact fun j _ => (e.choose_spec.2 A (T j)).symm

section Blocks

variable {B : I -> Type v} [forall i, Fintype (B i)]

omit [Nonempty I] in
private theorem push_embedding (m : (i : I) -> A i -> B i)
    (hm : forall i, Function.Injective (m i)) (T : Tensor F A) :
    ofTensor (push m T) = ofTensor T := by
  classical
  apply le_antisymm
  case a => exact Exists.intro (send F m) rfl
  case a =>
    let g : LocalMap F B A := fun i a b => if m i a = b then 1 else 0
    refine Exists.intro g ?_
    rw [actPush]
    have eq : (fun i z x => g i z (m i x)) = identity F A := by
      funext i z x
      simp only [g, (hm i).eq_iff, identity, eq_comm]
    rw [eq, actIdentity]

omit [Nonempty I] [forall i, Fintype (B i)] in
private theorem push_sum (m : (i : I) -> A i -> B i)
    {L : Type*} (s : Finset L) (T : L -> Tensor F A) :
    push m (s.sum T) = s.sum (fun j => push m (T j)) := by
  classical
  funext b
  simp only [push, act, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

end Blocks

omit [Nonempty I] in
/-- Every finite family of classes can be realized by tensors in
    common spaces whose ordinary sum realizes their direct sum. -/
theorem exists_joint_blocks {L : Type*} (s : Finset L) (b : L -> Classes.{t, v, w} I F) :
    Exists fun B : I -> Type v => Exists fun _ : (i : I) -> Fintype (B i) =>
      Exists fun T : L -> Tensor F B => And (forall j, Membership.mem s j -> ofTensor (T j) = b j)
        (ofTensor (s.sum T) = s.sum b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Exists.intro (fun _ => PUnit.{v+1}) (Exists.intro (fun _ => inferInstance)
      (Exists.intro (fun _ => 0) (And.intro (fun _ h => (Finset.notMem_empty _ h).elim) ?_)))
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ofRep_zero _ (fun _ => rfl)
  | @insert i s hi ih =>
    let B := ih.choose
    let : (j : I) -> Fintype (B j) := ih.choose_spec.choose
    let T := ih.choose_spec.choose_spec.choose
    have ht := ih.choose_spec.choose_spec.choose_spec
    have rep : Exists fun P : Presentation.{t, v, w} I F => ofRep P = b i := by
      refine induction (b i) ?_
      exact fun P => Exists.intro P rfl
    let P := rep.choose
    let C := fun j => Sum (P.alphabet j) (B j)
    let l : (j : I) -> P.alphabet j -> C j := fun _ => Sum.inl
    let r : (j : I) -> B j -> C j := fun _ => Sum.inr
    let U := fun j => if j = i then push l P.coeff else push r (T j)
    have h (j : L) (hj : Membership.mem s j) : U j = push r (T j) :=
      ite_eq_right (fun e => hi (e.subst hj))
    have u : U i = push l P.coeff := ite_eq_left rfl
    refine Exists.intro C (Exists.intro (fun _ => inferInstance) (Exists.intro U ?_))
    constructor
    case left =>
      intro j hj
      rcases Finset.mem_insert.mp hj with e | d
      case inl =>
        rw [e, u, push_embedding _ (fun _ => Sum.inl_injective)]
        exact rep.choose_spec
      case inr =>
        rw [h j d, push_embedding _ (fun _ => Sum.inr_injective)]
        exact ht.1 j d
    case right =>
      have q : s.sum U = push r (s.sum T) := by
        rw [push_sum]
        exact Finset.sum_congr rfl h
      rw [Finset.sum_insert (f := U) hi, Finset.sum_insert (f := b) hi]
      change ofTensor (U i + s.sum U) = b i + s.sum b
      rw [u, q, <- rep.choose_spec, <- ht.2]
      rfl

/-- The nonuniform sum bound is best possible given even the individual
    restriction classes, when the common output alphabets may be enlarged.
    This is an attainment result for one fixed placement and functional. -/
theorem placedPrice_sum_attained (hf : Monotone f) {a : Real} (ha : 0 < a)
    (x : I -> K) (pos : 0 < labelPrice f a (Set.range x)) {L : Type*}
    (s : Finset L) (T : L -> Tensor F A) :
    let d := labelPrice f a (Set.range x)
    Exists fun B : I -> Type v => Exists fun _ : (i : I) -> Fintype (B i) =>
      Exists fun U : L -> Tensor F B =>
        And (forall j, Membership.mem s j -> And (ofTensor (U j) = ofTensor (T j))
          (placedPrice f a x (U j) = placedPrice f a x (T j)))
          (placedPrice f a x (s.sum U) =
            massPrice d (s.sum fun j => priceMass d (placedPrice f a x (T j)))) := by
  intro d
  have e := exists_priceMass.{u, v, w, t} f hf ha x pos
  let b := fun j => ofTensor (T j)
  have blocks := exists_joint_blocks s b
  let B := blocks.choose
  let fin : (i : I) -> Fintype (B i) := blocks.choose_spec.choose
  let U := blocks.choose_spec.choose_spec.choose
  have h := blocks.choose_spec.choose_spec.choose_spec
  refine Exists.intro B (Exists.intro fin (Exists.intro U (And.intro ?_ ?_)))
  case refine_1 =>
    intro j hj
    have cls : ofTensor (U j) = ofTensor (T j) := h.1 j hj
    refine And.intro cls ?_
    rw [<- massPrice_priceMass pos (placedPrice f a x (U j)),
      <- massPrice_priceMass pos (placedPrice f a x (T j)),
      e.choose_spec.2 B (U j), e.choose_spec.2 A (T j), cls]
  case refine_2 =>
    have cls : ofTensor (s.sum U) = s.sum b := h.2
    rw [<- massPrice_priceMass pos (placedPrice f a x (s.sum U)),
      e.choose_spec.2 B (s.sum U), cls, map_sum]
    apply congrArg (massPrice d)
    exact Finset.sum_congr rfl (fun j _ => (e.choose_spec.2 A (T j)).symm)

end Classes

end TensorGeometry

end
