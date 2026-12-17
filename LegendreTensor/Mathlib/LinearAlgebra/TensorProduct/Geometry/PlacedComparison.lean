/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.IndexTransport
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointExistence

/-!
# Comparing sums at the occupied sites

Grouping indices preserves products and turns direct sum equality into
an upper bound. A binomial expansion removes the loss in comparing
two grouped sums term by term. The resulting comparison uses only the
output sites, including for repeated placements.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w t

private theorem beat_linear {r : NNReal} (h : 1 < r) :
    Exists fun n : Nat => (n + 1 : Nat) < r ^ n := by
  have p := pow_unbounded_of_one_lt 2 h
  let m := p.choose
  have two : (0 : NNReal) < 2 := zero_lt_two
  have q := pow_unbounded_of_one_lt ((m + 1 : Nat) : NNReal)
    ((one_lt_div two).mpr p.choose_spec)
  let k := q.choose
  have b : m * k + 1 <= (m + 1) * 2 ^ k := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      (Nat.one_le_pow k 2 (by decide))
  refine Exists.intro (m * k) ?_
  refine lt_of_le_of_lt (Nat.cast_le.mpr b) ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  have gap := q.choose_spec
  rw [div_pow] at gap
  have d := pow_pos two k
  have eq : (r ^ m) ^ k = (r ^ m) ^ k / 2 ^ k * 2 ^ k := (div_eq_iff d.ne').mp rfl
  exact (mul_lt_mul_of_pos_right gap d).trans_eq eq.symm

private theorem absorb_linear {x y : NNReal}
    (h : forall n : Nat, x ^ n <= ((n + 1 : Nat) : NNReal) * y ^ n) : x <= y := by
  by_cases z : y = 0
  case pos => simpa only [z, pow_one, mul_zero] using h 1
  case neg =>
    have hy : 0 < y := lt_of_le_of_ne bot_le (Ne.symm z)
    apply le_of_not_gt
    intro lt
    have e := beat_linear ((one_lt_div hy).mpr lt)
    have gap := e.choose_spec
    rw [div_pow] at gap
    have d := pow_pos hy e.choose
    have eq : x ^ e.choose = x ^ e.choose / y ^ e.choose * y ^ e.choose :=
      (div_eq_iff d.ne').mp rfl
    exact (mul_lt_mul_of_pos_right gap d).not_ge (eq.ge.trans (h _))

section Comparison

variable {A : Type*} [CommSemiring A]

private theorem upper_sum {I : Type*} (f : MonoidWithZeroHom A NNReal)
    (sub : forall x y, f (x + y) <= f x + f y) (s : Finset I) (g : I -> A) :
    f (s.sum g) <= s.sum (fun i => f (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sub _ _).trans (add_le_add le_rfl ih)

private theorem term_le_sum {I : Type*} (f : MonoidWithZeroHom A NNReal)
    (inc : forall x y, f x <= f (x + y)) (s : Finset I) (g : I -> A)
    (i : I) (hi : Membership.mem s i) : f (g i) <= f (s.sum g) := by
  classical
  rw [<- Finset.add_sum_erase s g hi]
  exact inc _ _

/-- A common multiplicative comparison survives addition with the same
    factor. Only monotonicity under adding a term and subadditivity
    are needed in addition to the multiplicative laws. -/
theorem compare_add (f : MonoidWithZeroHom A NNReal)
    (inc : forall x y, f x <= f (x + y))
    (sub : forall x y, f (x + y) <= f x + f y)
    {x y b d : A} {M : NNReal} (hx : f x <= M * f b) (hy : f y <= M * f d) :
    f (x + y) <= M * f (b + d) := by
  apply absorb_linear
  intro n
  rw [mul_pow, <- map_pow, <- map_pow, add_pow, add_pow]
  refine (upper_sum f sub _ _).trans ?_
  let g := fun k => b ^ k * d ^ (n - k) * (n.choose k : A)
  let v := fun k => x ^ k * y ^ (n - k) * (n.choose k : A)
  have each (k : Nat) (hk : Membership.mem (Finset.range (n + 1)) k) :
      f (v k) <= M ^ n * f ((Finset.range (n + 1)).sum g) := by
    refine le_trans ?_ (mul_le_mul' le_rfl (term_le_sum f inc _ g k hk))
    unfold v g
    simp only [map_mul, map_pow]
    have low := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have step := mul_le_mul' (pow_le_pow_left' hx k) (pow_le_pow_left' hy (n - k))
    rw [mul_pow, mul_pow, mul_mul_mul_comm, <- pow_add, Nat.add_sub_of_le low] at step
    rw [<- mul_assoc (M ^ n)]
    exact mul_le_mul' step le_rfl
  have total := (Finset.range (n + 1)).sum_le_card_nsmul _ _ each
  rw [Finset.card_range, nsmul_eq_mul] at total
  exact total

/-- The same factor works for a finite family of comparisons. -/
theorem compare_sum {J : Type*} (f : MonoidWithZeroHom A NNReal)
    (inc : forall x y, f x <= f (x + y))
    (sub : forall x y, f (x + y) <= f x + f y)
    (s : Finset J) (x b : J -> A) {M : NNReal}
    (h : forall i, Membership.mem s i -> f (x i) <= M * f (b i)) :
    f (s.sum x) <= M * f (s.sum b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact compare_add f inc sub (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Comparison

variable {S : Type u} {I : Type t} {F : Type w} {A B : I -> Type v}
    [Fintype S] [Fintype I] [Field F] [forall i, Fintype (A i)]

open Classical in
private def groupedMap (x : I -> S) (g : LocalMap F A B) :
    LocalMap F (Bundle A x) (Bundle B x) :=
  fun _ b a => Finset.univ.prod (fun i => g i.val (b i) (a i))

open Classical in
private theorem placed_act (x : I -> S) (g : LocalMap F A B) (T : Tensor F A) :
    act (groupedMap x g) (placed T x) = placed (act g T) x := by
  funext b
  have e := (bundleEquiv B x).surjective b
  rw [<- e.choose_spec]
  let y := e.choose
  unfold act
  rw [<- Equiv.sum_comp (bundleEquiv A x)]
  simp only [placed, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (fun u => u * T a)
  exact Fintype.prod_fiberwise x (fun i => g i (y i) (a i))

open Classical in
/-- Group the local maps at coincident outputs. -/
theorem Restricts.placed_at {T : Tensor F A} {U : Tensor F B} (x : I -> S)
    (h : Restricts U T) : Restricts (placed U x) (placed T x) := by
  refine Exists.intro (groupedMap x h.choose) ?_
  rw [placed_act, h.choose_spec]

namespace Classes

/-- Repackage classes with one grouped alphabet at each occupied site. -/
def regroup (x : I -> S) : Classes.{t, v, w} I F -> Classes.{u, max v t, w} S F :=
  Quotient.lift (fun P => atSites P.coeff x) (by
    intro P Q h
    apply Quotient.sound
    exact And.intro (Restricts.placed_at x h.1) (Restricts.placed_at x h.2))

/-- Grouping respects restrictions on the original list of indices. -/
theorem regroup_mono (x : I -> S) : Monotone (regroup.{u, v, w, t} (F := F) x) := by
  intro a b
  refine induction a ?_
  intro p
  refine induction b ?_
  intro q h
  exact Restricts.placed_at x (ofRep_le.mp h)

open Classical in
private theorem product_group (x : I -> S) (P Q : Presentation.{t, v, w} I F) :
    atSites (tensor P.coeff Q.coeff) x = atSites P.coeff x * atSites Q.coeff x := by
  let C : Presentation.{u, max v t, w} S F :=
    { alphabet := _, coeff := placed (tensor P.coeff Q.coeff) x }
  let D : Presentation.{u, max v t, w} S F :=
    { alphabet := _, coeff := tensor (placed P.coeff x) (placed Q.coeff x) }
  let e := fun s => Equiv.arrowProdEquivProdArrow (Subtype (fun i => x i = s))
    (fun i => P.alphabet i.val) (fun i => Q.alphabet i.val)
  exact ofEquiv (A := C) (B := D) e (fun _ => rfl)

/-- Grouped products are exact even if several indices coincide. -/
theorem regroup_mul (x : I -> S) (a b : Classes.{t, v, w} I F) :
    regroup x (a * b) = regroup x a * regroup x b := by
  refine induction a ?_
  intro p
  refine induction b ?_
  intro q
  exact product_group x p q

open Classical in
private theorem add_group (x : I -> S) (P Q : Presentation.{t, v, w} I F) :
    atSites (direct P.coeff Q.coeff) x <= atSites P.coeff x + atSites Q.coeff x := by
  let Z := fun i => Sum (P.alphabet i) (Q.alphabet i)
  let l := push (Y := Z) (fun _ => Sum.inl) P.coeff
  let r := push (Y := Z) (fun _ => Sum.inr) Q.coeff
  have left : Restricts (placed l x) (placed P.coeff x) :=
    Restricts.placed_at x (Exists.intro (send F (fun _ => Sum.inl)) rfl)
  have right : Restricts (placed r x) (placed Q.coeff x) :=
    Restricts.placed_at x (Exists.intro (send F (fun _ => Sum.inr)) rfl)
  exact (Restricts.addDirect (placed l x) (placed r x)).trans
    (Restricts.directSum left right)

/-- Mixed block assignments at a repeated site are unused. At unoccupied
    sites the two tags can be erased by the local map. -/
theorem regroup_add_le (x : I -> S) (a b : Classes.{t, v, w} I F) :
    regroup x (a + b) <= regroup x a + regroup x b := by
  refine induction a ?_
  intro p
  refine induction b ?_
  intro q
  exact add_group x p q

open Classical in
private theorem regroup_one (x : I -> S) :
    regroup x (1 : Classes.{t, v, w} I F) = 1 := by
  let D : Presentation.{u, max v t, w} S F :=
    { alphabet := _, coeff := placed (Presentation.unit.{t, v, w} I F).coeff x }
  exact ofEquiv (A := D) (B := Presentation.unit S F)
    (fun s => Equiv.ofUnique (Bundle (fun _ : I => PUnit.{v+1}) x s)
      PUnit.{max v t + 1}) (fun _ => rfl)

variable (f : RingHom (Classes.{u, max v t, w} S F) NNReal)

/-- Evaluate a grouped tensor. The original multiplication law survives,
    but the additive law can depend on the occupied set. -/
def placedValue (x : I -> S) : MonoidWithZeroHom (Classes.{t, v, w} I F) NNReal where
  toFun a := f (regroup x a)
  map_zero' := by
    have eq : regroup x (0 : Classes.{t, v, w} I F) = 0 :=
      ofRep_zero _ (fun _ => rfl)
    rw [eq, map_zero]
  map_one' := by rw [regroup_one, map_one]
  map_mul' a b := by rw [regroup_mul, map_mul]

/-- A common comparison at the output placement passes to finite sums
    without introducing any further factor. -/
theorem placedValue_compare [Nonempty I] (hf : Monotone f) (x : I -> S)
    {J : Type*} (s : Finset J) (T U : J -> Classes.{t, v, w} I F) (M : NNReal)
    (h : forall j, Membership.mem s j -> placedValue f x (T j) <= M * placedValue f x (U j)) :
    placedValue f x (s.sum T) <= M * placedValue f x (s.sum U) := by
  refine compare_sum _ ?_ ?_ s T U h
  case refine_1 =>
    intro a b
    apply hf
    apply regroup_mono
    simpa only [add_zero] using addMono (le_refl a) (zero_le_class b)
  case refine_2 =>
    intro a b
    change f (regroup x (a + b)) <= f (regroup x a) + f (regroup x b)
    rw [<- map_add]
    exact hf (regroup_add_le x a b)

variable [Nonempty I]

omit [Nonempty I] in
/-- The ordinary sum of tensors restricts from the sum of their classes. -/
theorem ofTensor_sum_le {J : Type*} (s : Finset J) (T : J -> Tensor F A) :
    ofTensor (s.sum T) <= s.sum (fun j => ofTensor (T j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact (ofRep_zero _ (fun _ => rfl)).le
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have h : ofTensor (T j + s.sum T) <= ofTensor (T j) + ofTensor (s.sum T) :=
      Restricts.addDirect _ _
    exact h.trans (addMono le_rfl ih)

/-- A finite ordinary sum is bounded by any family of comparison tensors,
    charged jointly on the original output indices. -/
theorem atSites_sum_compare (hf : Monotone f) (x : I -> S) {J : Type*} (s : Finset J)
    (T : J -> Tensor F A) (U : J -> Classes.{t, v, w} I F) (M : NNReal)
    (h : forall j, Membership.mem s j -> f (atSites (T j) x) <= M * placedValue f x (U j)) :
    f (atSites (s.sum T) x) <= M * placedValue f x (s.sum U) := by
  have b := hf (regroup_mono x (ofTensor_sum_le s T))
  exact b.trans (placedValue_compare f hf x s (fun j => ofTensor (T j)) U M h)

/-- The uniform cost uses a shared label only on occupied sites. -/
theorem atSites_sum_le (hf : Monotone f) (x : I -> S) {J : Type*} (s : Finset J)
    (T : J -> Tensor F A) (M : NNReal)
    (h : forall j, Membership.mem s j -> f (atSites (T j) x) <= M) :
    f (atSites (s.sum T) x) <= M * placedValue f x (s.card : Classes.{t, v, w} I F) := by
  have c := atSites_sum_compare f hf x s T (fun _ => 1) M
    (fun j hj => by rw [map_one, mul_one]; exact h j hj)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using c

omit [Nonempty I] in
/-- A positive natural scalar on the original sites is a single shared
    label on the occupied sites after grouping. -/
theorem placedValue_nat (x : I -> S) (n : Nat) (hn : 0 < n) :
    placedValue f x (n : Classes.{t, v, w} I F) =
      f (ofTensor (shared F (Set.range x)
        (ULift.up.{t} (ULift.up.{v} (Fin.mk 0 hn))))) := by
  have h : (n : Classes.{t, v, w} I F) = ofRep (label I F (ULift.{v} (Fin n))) := by
    rw [labelCard, Fintype.card_ulift, Fintype.card_fin]
  rw [h]
  exact congrArg f (atSites_diagonal F x (ULift.up.{v} (Fin.mk 0 hn)))

/-- Sharp uniform overhead for a nonzero ordinary sum. The selected
    summand maximizes the unscaled value and is itself nonzero. The
    logarithmic charge depends only on the occupied output sites. -/
theorem bitPrice_sum_le (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (x : I -> S) {J : Type*} (s : Finset J) (hs : s.Nonempty) (T : J -> Tensor F A)
    (hne : Not (s.sum T = 0)) :
    Exists fun j => And (Membership.mem s j) (And (Not (T j = 0))
      (And (forall k, Membership.mem s k -> f (atSites (T k) x) <= f (atSites (T j) x))
        (bitPrice f a (atSites (s.sum T) x) <= bitPrice f a (atSites (T j) x) +
          labelPrice f a (Set.range x) * (Real.log s.card / Real.log 2)))) := by
  let i := Classical.arbitrary I
  let : Nonempty S := Nonempty.intro (x i)
  have e := s.exists_max_image (fun j => f (atSites (T j) x)) hs
  have h := atSites_sum_le f hf x s T (f (atSites (T e.choose) x)) e.choose_spec.2
  have n := Finset.card_pos.mpr hs
  rw [placedValue_nat f x s.card n] at h
  have good := hf (one_le_atSites (s.sum T) x hne)
  rw [map_one] at good
  have pos := zero_lt_one.trans_le (NNReal.one_le_coe.mpr good)
  have u := NNReal.coe_le_coe.mpr h
  rw [NNReal.coe_mul] at u
  have top : Not ((f (atSites (T e.choose) x) : Real) = 0) := by
    intro bad
    rw [bad, zero_mul] at u
    exact pos.not_ge u
  refine Exists.intro e.choose (And.intro e.choose_spec.1
    (And.intro ?_ (And.intro e.choose_spec.2 ?_)))
  case refine_1 =>
    intro hz
    apply top
    have h0 : atSites (T e.choose) x = 0 := by
      rw [hz]
      exact ofRep_zero _ (fun _ => rfl)
    rw [h0, map_zero, NNReal.coe_zero]
  case refine_2 =>
    have k := Real.log_le_log pos u
    let z := ULift.up.{t} (ULift.up.{v} (Fin.mk 0 n))
    have occ : Set.range x (x i) := Exists.intro i rfl
    have lo := hf (one_le_shared F (Set.range x) (x i) occ z)
    rw [map_one] at lo
    have nz := (zero_lt_one.trans_le (NNReal.one_le_coe.mpr lo)).ne'
    rw [Real.log_mul top nz] at k
    have b := mul_le_mul_of_nonneg_left k (div_nonneg ha (Real.log_nonneg one_le_two))
    rw [mul_add] at b
    have val := bitPrice_shared f hf a (Set.range x) (x i) occ z
    rw [Fintype.card_ulift, Fintype.card_ulift, Fintype.card_fin] at val
    exact b.trans_eq (congrArg (fun r => bitPrice f a (atSites (T e.choose) x) + r) val)

/-- Every placement attains the output-site charge on a sum of unit
    classes. Take one basis tensor for each symbol of a diagonal. -/
theorem bitPrice_sum_attained (hf : Monotone f) (a : Real) (x : I -> S)
    (J : Type v) [Fintype J] [Nonempty J] :
    Exists fun T : J -> Tensor F (fun _ : I => J) =>
      And (forall j, atSites (T j) x = 1)
        (And (Finset.univ.sum T = diagonal I F J)
          (bitPrice f a (atSites (Finset.univ.sum T) x) =
            labelPrice f a (Set.range x) * (Real.log (Fintype.card J) / Real.log 2))) := by
  classical
  let T : J -> Tensor F (fun _ : I => J) :=
    fun j y => if (fun _ : I => j) = y then 1 else 0
  have unit (j : J) : ofTensor (T j) = 1 := by
    apply le_antisymm
    case a =>
      rw [<- labelUnit]
      refine Exists.intro (send F (fun _ _ => j)) ?_
      change push (fun _ _ => j) (diagonal I F PUnit.{v+1}) = T j
      funext y
      rw [pushDiagonal]
      simp [T]
    case a =>
      have h : T j (fun _ => j) = 1 := ite_eq_left rfl
      exact Restricts.unitOfEntry (Classical.arbitrary I) (fun _ => j)
        (show IsUnit (T j (fun _ => j)) by rw [h]; exact isUnit_one)
  have diag : Finset.univ.sum T = diagonal I F J := by
    funext y
    rw [Finset.sum_apply, diagonal]
    apply Finset.sum_congr rfl
    intro j _
    split <;> rfl
  refine Exists.intro T (And.intro ?_ (And.intro diag ?_))
  case refine_1 =>
    intro j
    change regroup x (ofTensor (T j)) = _
    rw [unit, regroup_one]
  case refine_2 =>
    let i := Classical.arbitrary I
    let z := Classical.arbitrary J
    rw [diag, atSites_diagonal F x z]
    have h := bitPrice_shared f hf a (Set.range x) (x i)
      (Exists.intro i rfl) (ULift.up.{t} z)
    rw [Fintype.card_ulift] at h
    exact h

open Classical in
/-- A logarithmic price with negative infinity on the zero tensor.
    At scale zero every nonzero tensor has price zero. -/
def placedPrice (a : Real) (x : I -> S) (T : Tensor F A) : WithBot Real :=
  if T = 0 then Bot.bot else (bitPrice f a (atSites T x) : WithBot Real)

/-- The output-site bound with the zero convention of Section 3.
    Only the occupied output sites enter the logarithmic overhead. -/
theorem placedPrice_sum_le (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (x : I -> S) {J : Type*} (s : Finset J) (hs : s.Nonempty) (T : J -> Tensor F A) :
    placedPrice f a x (s.sum T) <= s.sup' hs (fun j => placedPrice f a x (T j)) +
      ((labelPrice f a (Set.range x) * (Real.log s.card / Real.log 2) : Real) : WithBot Real) := by
  classical
  by_cases hz : s.sum T = 0
  case pos =>
    rw [placedPrice, ite_eq_left hz]
    exact bot_le
  case neg =>
    have e := bitPrice_sum_le f hf ha x s hs T hz
    have small := Finset.le_sup' (fun j => placedPrice f a x (T j)) e.choose_spec.1
    have h : placedPrice f a x (T e.choose) =
        (bitPrice f a (atSites (T e.choose) x) : WithBot Real) := by
      rw [placedPrice, ite_eq_right e.choose_spec.2.1]
    rw [h] at small
    rw [placedPrice, ite_eq_right hz]
    have cmp := WithBot.coe_le_coe.mpr e.choose_spec.2.2.2
    rw [WithBot.coe_add] at cmp
    exact cmp.trans (add_le_add_left small _)

end Classes

end TensorGeometry

end
