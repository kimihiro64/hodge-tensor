/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightedLabels
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# The logarithmic price of a shared label

Section 3 of Arithmetic tensor geometry. Compare arbitrary powers on a
fixed nonempty reader set. This treats every positive width, even when
the spectral value is one. Joining intersecting sets gives the triangle
inequality and the placement pseudometric at nonnegative scale.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {S : Type u} {F : Type w} {J K : Type v}
    [Fintype S] [Field F] [Fintype J] [Fintype K]

/-- Comparison of arbitrary powers on the same nonempty set of readers. -/
theorem shared_pow_le (F : Type w) [Field F] (p : S -> Prop) (o : S) (ho : p o)
    (z : J) (w : K) (a b : Nat) (h : Fintype.card J ^ a <= Fintype.card K ^ b) :
    ofTensor (shared F p z) ^ a <= ofTensor (shared F p w) ^ b := by
  have l := shared_power F p z a
  have r := shared_power F p w b
  let i : Fintype l.choose := l.choose_spec.choose
  let j : Fintype r.choose := r.choose_spec.choose
  have il := l.choose_spec.choose_spec
  have jr := r.choose_spec.choose_spec
  rw [il.choose_spec.2, jr.choose_spec.2]
  exact Restricts.shared_of_card_le p o ho il.choose jr.choose
    (by rw [il.choose_spec.1, jr.choose_spec.1]; exact h)

/-- Discard all but one symbol at a reader. -/
theorem one_le_shared (F : Type w) [Field F] (p : S -> Prop) (o : S) (ho : p o) (z : J) :
    1 <= ofTensor (shared F p z) := by
  let : Nonempty J := Nonempty.intro z
  simpa only [pow_zero, pow_one] using
    shared_pow_le F p o ho z z 0 1 (by rw [pow_zero, pow_one]; exact Fintype.card_pos)

private theorem slope {A B C D : Real} (a : 0 <= A) (b : 0 <= B)
    (d : 0 <= D) (db : D <= B)
    (h : forall n m : Nat, n * A <= m * B -> n * C <= m * D) :
    C * B <= A * D := by
  rcases b.eq_or_lt with zero | pos
  case inl =>
    rw [<- zero, <- le_antisymm d (db.trans zero.ge), mul_zero, mul_zero]
  case inr =>
    apply le_of_not_gt
    intro bad
    have wide := Archimedean.arch (B * D + 1) (sub_pos.mpr bad)
    let n := wide.choose
    have gap : B * D + 1 <= n * (C * B - A * D) := by
      rw [<- nsmul_eq_mul]
      exact wide.choose_spec
    let x := n * A / B
    have xp : 0 <= x := div_nonneg (mul_nonneg (Nat.cast_nonneg n) a) b
    have eq : x * B = n * A := ((div_eq_iff pos.ne').mp rfl).symm
    let m := Nat.floor x + 1
    have mn : n * A <= m * B := by
      rw [Nat.cast_add, Nat.cast_one, <- eq]
      exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le b
    have ub : m * B <= n * A + B := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, <- eq]
      exact add_le_add (mul_le_mul_of_nonneg_right (Nat.floor_le xp) b) le_rfl
    have l := mul_le_mul_of_nonneg_right (h n m mn) b
    have r := mul_le_mul_of_nonneg_right ub d
    linarith only [gap, l, r]

variable (f : RingHom (Classes.{u, v, w} S F) NNReal)

private theorem shared_value_one (hf : Monotone f) (p : S -> Prop)
    (o : S) (ho : p o) (z : J) : 1 <= (f (ofTensor (shared F p z)) : Real) := by
  have t := hf (one_le_shared F p o ho z)
  rw [map_one] at t
  exact NNReal.one_le_coe.mpr t

/-- Logarithmic bounds from the unit and full-label restrictions. -/
theorem log_shared_bounds (hf : Monotone f) (p : S -> Prop) (o : S) (ho : p o) (z : J) :
    And (0 <= Real.log (f (ofTensor (shared F p z)) : Real))
      (Real.log (f (ofTensor (shared F p z)) : Real) <= Real.log (Fintype.card J)) := by
  have ge := shared_value_one f hf p o ho z
  have le := NNReal.coe_le_coe.mpr (hf (shared_le_card p z))
  rw [map_natCast, NNReal.coe_natCast] at le
  exact And.intro (Real.log_nonneg ge) (Real.log_le_log (zero_lt_one.trans_le ge) le)

private theorem log_compare (hf : Monotone f) (p : S -> Prop) (o : S) (ho : p o)
    (z : J) (w : K) :
    Real.log (f (ofTensor (shared F p z)) : Real) * Real.log (Fintype.card K) <=
      Real.log (Fintype.card J) * Real.log (f (ofTensor (shared F p w)) : Real) := by
  let : Nonempty J := Nonempty.intro z
  let : Nonempty K := Nonempty.intro w
  have e := log_shared_bounds f hf p o ho w
  apply slope (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _) e.1 e.2
  intro n m cmp
  have l : 0 < (Fintype.card J : Real) := Nat.cast_pos.mpr Fintype.card_pos
  have r : 0 < (Fintype.card K : Real) := Nat.cast_pos.mpr Fintype.card_pos
  rw [<- Real.log_pow, <- Real.log_pow] at cmp
  have h := (Real.log_le_log_iff (pow_pos l n) (pow_pos r m)).mp cmp
  rw [<- Nat.cast_pow, <- Nat.cast_pow, Nat.cast_le] at h
  have q := NNReal.coe_le_coe.mpr (hf (shared_pow_le F p o ho z w n m h))
  rw [map_pow, map_pow, NNReal.coe_pow, NNReal.coe_pow] at q
  have t := shared_value_one f hf p o ho z
  rw [<- Real.log_pow, <- Real.log_pow]
  exact Real.log_le_log (pow_pos (zero_lt_one.trans_le t) n) q

/-- Exact price comparison across every pair of positive alphabet sizes.
    Neither alphabet must have size greater than one. -/
theorem log_shared_ratio (hf : Monotone f) (p : S -> Prop) (o : S) (ho : p o)
    (z : J) (w : K) :
    Real.log (f (ofTensor (shared F p z)) : Real) * Real.log (Fintype.card K) =
      Real.log (Fintype.card J) * Real.log (f (ofTensor (shared F p w)) : Real) := by
  refine le_antisymm (log_compare f hf p o ho z w) ?_
  rw [mul_comm, mul_comm _ (Real.log (Fintype.card K))]
  exact log_compare f hf p o ho w z

/-- Readers can be discarded without changing the other outputs. -/
theorem shared_mono (F : Type w) [Field F] {p q : S -> Prop}
    (h : forall s, p s -> q s) (z : J) :
    ofTensor (shared F p z) <= ofTensor (shared F q z) := by
  classical
  let e : (s : S) -> J -> J := fun s j => if p s then j else z
  refine Exists.intro (send F e) ?_
  change push e (shared F q z) = shared F p z
  unfold shared
  rw [pushPush]
  congr 1
  funext s j
  by_cases t : p s
  case pos => simp [e, t, h s t]
  case neg => simp [e, t]

/-- A label with precisely one reader represents the unit. -/
theorem shared_single (F : Type w) [Field F] (o : S) (z : J) :
    ofTensor (shared F (fun s => s = o) z) = 1 := by
  classical
  refine le_antisymm ?_ (one_le_shared F (fun s => s = o) o rfl z)
  let g : LocalMap F (fun _ : S => PUnit.{v+1}) (fun _ => J) :=
    fun s y _ => if s = o then 1 else if z = y then 1 else 0
  refine Exists.intro g ?_
  change act g (fun _ => 1) = shared F (fun s => s = o) z
  funext y
  rw [shared, pushDiagonal]
  rw [Finset.sum_eq_single (y o) (fun j _ ne => by
    apply ite_eq_right
    intro hj
    exact ne (by simpa only [ite_true] using congrFun hj o)) (by simp)]
  have eq (s : S) : g s (y s) PUnit.unit =
      identity F (fun _ => J) s (y s) (if s = o then y o else z) := by
    by_cases h : s = o
    case pos => subst s; simp [g, identity]
    case neg => simp [g, h, identity]
  have ht (x : S -> PUnit.{v+1}) : kernel g y x =
      kernel (identity F (fun _ => J)) y (fun s => if s = o then y o else z) :=
    Finset.prod_congr rfl (fun s _ => eq s)
  simp only [act, ht, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_unique, one_smul, kernelIdentity]

/-- A common reader checks equality once. Sites outside the union
    receive a fixed basis vector, with no assumption of full coverage. -/
theorem shared_union_le (F : Type w) [Field F] (p q : S -> Prop) (o : S)
    (ho : p o) (ko : q o) (z : J) :
    ofTensor (shared F (fun s => Or (p s) (q s)) z) <=
      ofTensor (shared F p z) * ofTensor (shared F q z) := by
  classical
  generalize hr : (fun s => Or (p s) (q s)) = r
  let g : LocalMap F (fun _ : S => Prod J J) (fun _ => J) :=
    fun s y x =>
      if s = o then (if x.1 = x.2 then identity F (fun _ => J) s y x.1 else 0)
      else identity F (fun _ => J) s y (if p s then x.1 else x.2)
  refine Exists.intro g ?_
  change act g (tensor (shared F p z) (shared F q z)) = shared F r z
  unfold shared
  rw [<- pushTensor, actPush]
  funext y
  rw [act_diagonal_pair, pushDiagonal]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i (fun j _ ne => by
    apply Finset.prod_eq_zero (Finset.mem_univ o)
    simp [g, ho, ko, Ne.symm ne]) (by simp)]
  have eq (s : S) :
      g s (y s) ((if p s then i else z), (if q s then i else z)) =
        identity F (fun _ => J) s (y s) (if r s then i else z) := by
    have rs : r s = Or (p s) (q s) := (congrFun hr s).symm
    by_cases h : s = o
    case pos => subst s; simp [g, ho, ko, rs]
    case neg => by_cases hp : p s <;> simp [g, h, hp, rs]
  unfold kernel
  simp only [eq]
  refine (kernelIdentity F y (fun s => if r s then i else z)).trans ?_
  split <;> rfl

/-- Scale times the binary logarithm of a positive spectral value.
    Use this real coordinate only for nonzero tensor classes. -/
def bitPrice (a : Real) (x : Classes.{u, v, w} S F) : Real :=
  a / Real.log 2 * Real.log (f x : Real)

/-- A distinguished symbol in the binary alphabet in the chosen universe. -/
def binaryZero := ULift.up.{v} (0 : Fin 2)

/-- Price of a binary symbol shared on a nonempty set of sites.
    Empty reader sets are excluded from the shared-label laws. -/
def labelPrice (a : Real) (p : S -> Prop) : Real :=
  bitPrice f a (ofTensor (shared F p binaryZero.{v}))

private theorem two_pos_log : 0 < Real.log 2 :=
  Real.log_pos (by linarith)

/-- Each binary price determines every positive width at the same readers.
    The scale may be zero. -/
theorem bitPrice_shared (hf : Monotone f) (a : Real) (p : S -> Prop)
    (o : S) (ho : p o) (z : J) :
    bitPrice f a (ofTensor (shared F p z)) =
      labelPrice f a p * (Real.log (Fintype.card J) / Real.log 2) := by
  have h := log_shared_ratio f hf p o ho z binaryZero.{v}
  rw [Fintype.card_ulift, Fintype.card_fin, Nat.cast_ofNat] at h
  unfold labelPrice bitPrice
  rw [<- mul_div_assoc]
  apply ((div_eq_iff two_pos_log.ne').mpr _).symm
  rw [mul_assoc, mul_assoc, h, mul_comm (Real.log (Fintype.card J))]

/-- Full sharing has the given scale. -/
theorem labelPrice_all (a : Real) : labelPrice f a (fun _ => True) = a := by
  have full : shared F (fun _ : S => True) binaryZero.{v} =
      diagonal S F (ULift.{v} (Fin 2)) := by
    unfold shared
    simp only [ite_true, pushId]
  unfold labelPrice bitPrice
  rw [full]
  change a / Real.log 2 * Real.log (f (ofRep (label S F (ULift.{v} (Fin 2)))) : Real) = a
  rw [map_label, NNReal.coe_natCast, Fintype.card_ulift, Fintype.card_fin, Nat.cast_ofNat]
  exact ((div_eq_iff two_pos_log.ne').mp rfl).symm

/-- A label confined to one site has zero price. -/
theorem labelPrice_single (a : Real) (o : S) :
    labelPrice f a (fun s => s = o) = 0 := by
  unfold labelPrice bitPrice
  rw [shared_single, map_one, NNReal.coe_one, Real.log_one, mul_zero]

/-- Discarding readers cannot increase price at nonnegative scale. -/
theorem labelPrice_mono (hf : Monotone f) {a : Real} (ha : 0 <= a)
    {p q : S -> Prop} (o : S) (ho : p o) (h : forall s, p s -> q s) :
    labelPrice f a p <= labelPrice f a q := by
  have ge := shared_value_one f hf p o ho binaryZero.{v}
  have le := NNReal.coe_le_coe.mpr (hf (shared_mono F h binaryZero.{v}))
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le ge) le)
    (div_nonneg ha two_pos_log.le)

/-- Joining labels at a common reader gives subadditivity on intersecting sets. -/
theorem labelPrice_union (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (p q : S -> Prop) (o : S) (ho : p o) (ko : q o) :
    labelPrice f a (fun s => Or (p s) (q s)) <= labelPrice f a p + labelPrice f a q := by
  have pos (r : S -> Prop) (hr : r o) :=
    zero_lt_one.trans_le (shared_value_one f hf r o hr binaryZero.{v})
  have h := NNReal.coe_le_coe.mpr (hf (shared_union_le F p q o ho ko binaryZero.{v}))
  rw [map_mul, NNReal.coe_mul] at h
  have le := Real.log_le_log (pos (fun s => Or (p s) (q s)) (Or.inl ho)) h
  rw [Real.log_mul (pos p ho).ne' (pos q ko).ne'] at le
  unfold labelPrice bitPrice
  rw [<- mul_add]
  exact mul_le_mul_of_nonneg_left le (div_nonneg ha two_pos_log.le)

/-- Every nonempty label costs between zero and full sharing. -/
theorem labelPrice_bounds (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (p : S -> Prop) (o : S) (ho : p o) :
    And (0 <= labelPrice f a p) (labelPrice f a p <= a) := by
  have lo := labelPrice_mono f hf ha (p := fun s => s = o) (q := p)
    o rfl (fun s h => by rw [h]; exact ho)
  have hi := labelPrice_mono f hf ha (q := fun _ => True) o ho (fun _ _ => trivial)
  rw [labelPrice_single] at lo
  rw [labelPrice_all] at hi
  exact And.intro lo hi

/-- Distance is the price of a binary wire joining the two sites. -/
def wireDist (a : Real) (x y : S) : Real :=
  labelPrice f a (fun s => Or (s = x) (s = y))

/-- The price of sharing dominates every pair distance among the readers. -/
theorem wireDist_le_labelPrice (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (p : S -> Prop) {x y : S} (hx : p x) (hy : p y) :
    wireDist f a x y <= labelPrice f a p := by
  apply labelPrice_mono f hf ha x (Or.inl rfl)
  intro s h
  rcases h with ex | ey
  case inl => rw [ex]; exact hx
  case inr => rw [ey]; exact hy

/-- Triangle inequality by testing equality at the middle site. -/
theorem wireDist_triangle (hf : Monotone f) {a : Real} (ha : 0 <= a) (x y z : S) :
    wireDist f a x z <= wireDist f a x y + wireDist f a y z := by
  let p := fun s => Or (s = x) (s = y)
  let q := fun s => Or (s = y) (s = z)
  exact le_trans (wireDist_le_labelPrice f hf ha (fun s => Or (p s) (q s))
    (Or.inl (Or.inl rfl)) (Or.inr (Or.inr rfl)))
    (labelPrice_union f hf ha p q y (Or.inr rfl) (Or.inl rfl))

/-- The placement pseudometric at any nonnegative scale. The structure
    is explicit so different points on the same sites can coexist. -/
@[instance_reducible]
def wirePseudoMetric (hf : Monotone f) {a : Real} (ha : 0 <= a) : PseudoMetricSpace S where
  dist := wireDist f a
  dist_self x := by
    unfold wireDist
    simp only [or_self, labelPrice_single]
  dist_comm x y := by
    unfold wireDist
    exact congrArg (labelPrice f a) (funext (fun _ => propext or_comm))
  dist_triangle := wireDist_triangle f hf ha

end TensorGeometry.Classes

end
