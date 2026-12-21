/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightedCut

/-!
# Sharp maximum law for finite cut prices

For a nonnegative combination of log ranks on proper cuts, the direct-sum
maximum law with a uniform finite additive cost holds exactly when all
positive-weight cuts give the same unordered bipartition. Its optimal
additive cost is total mass times log two. Two shared labels suffice to
disprove every uniform bound otherwise.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

namespace WeightedCut

universe v

variable {S T : Type*} {c : T -> S -> Prop} {w : T -> Real}

/-- Two cuts agree as unordered bipartitions. -/
def Same (p q : S -> Prop) : Prop :=
  Or (p = q) (forall s, p s <-> Not (q s))

/-- Reversing the comparison does not change the unordered cut. -/
theorem Same.symm {p q : S -> Prop} (h : Same p q) : Same q p := by
  rcases h with h | h
  next =>
    exact Or.inl h.symm
  next =>
    refine Or.inr fun s => ?_
    specialize h s
    tauto

/-- Zero-weight cuts impose no constraint. -/
def Aligned (c : T -> S -> Prop) (w : T -> Real) : Prop :=
  forall i j, 0 < w i -> 0 < w j -> Same (c i) (c j)

/-- A pair of inequivalent cuts has a reader set separated by the first
but contained in a single side of the second. -/
theorem witness {p q : S -> Prop} (hp : Nonempty (Subtype p))
    (hn : Nonempty (Subtype (fun s => Not (p s)))) (h : Not (Same p q)) :
    Exists fun A => And (Separates p A) (Not (Separates q A)) := by
  classical
  by_contra fail
  have diff (x y : S) (hx : p x) (hy : Not (p y)) (same : q x <-> q y) : False := by
    apply fail
    refine Exists.intro (fun s => q s <-> q x) (And.intro ?_ ?_)
    next =>
      exact And.intro (Exists.intro x (And.intro hx Iff.rfl))
        (Exists.intro y (And.intro hy same.symm))
    next =>
      intro both
      exact both.2.choose_spec.1 (both.2.choose_spec.2.mpr
        (both.1.choose_spec.2.mp both.1.choose_spec.1))
  let x := Classical.choice hp
  let y := Classical.choice hn
  have xy := diff x.val y.val x.property y.property
  apply h
  by_cases a : q x.val
  next =>
    have b : Not (q y.val) := fun v => xy (iff_of_true a v)
    refine Or.inl (funext fun s => propext (Iff.intro ?_ ?_))
    next =>
      exact fun ps => Classical.byContradiction fun v =>
        diff s y.val ps y.property (iff_of_false v b)
    next =>
      exact fun qs => Classical.byContradiction fun v =>
        diff x.val s x.property v (iff_of_true a qs)
  next =>
    have b : q y.val := Classical.byContradiction fun v => xy (iff_of_false a v)
    refine Or.inr fun s => Iff.intro ?_ ?_
    next =>
      exact fun ps qs => diff s y.val ps y.property (iff_of_true qs b)
    next =>
      exact fun qs => Classical.byContradiction fun v =>
        diff x.val s x.property v (iff_of_false a qs)

variable [Fintype S] {X Y : S -> Type v} [forall s, Fintype (X s)] [forall s, Fintype (Y s)]

open Classical in
private theorem flip_le {p q : S -> Prop} (h : forall s, p s <-> Not (q s))
    (A : Tensor Real X) : (flatten p A).rank <= (flatten q A).rank := by
  classical
  let f (x : Side p X) : Side (fun s => Not (q s)) X :=
    fun s => x (Subtype.mk s.val ((h s.val).mpr s.property))
  let g (y : Side (fun s => Not (p s)) X) : Side q X :=
    fun s => y (Subtype.mk s.val (fun a => (h s.val).mp a s.property))
  have eq : flatten p A = (flatten q A).transpose.submatrix f g := by
    apply Matrix.ext
    intro x y
    let e := Equiv.piEquivPiSubtypeProd p X
    have step (d : (s : S) -> X s) :
        flatten p A (e d).1 (e d).2 = flatten q A (g (e d).2) (f (e d).1) :=
      (flatten_split p A d).trans (flatten_split q A d).symm
    have he := step (e.symm (x, y))
    rw [e.apply_symm_apply] at he
    exact he
  rw [eq]
  exact (Matrix.rank_submatrix_le _ f g).trans (Matrix.rank_transpose _).le

open Classical in
/-- Exchanging the two sides of a cut preserves the rank. -/
theorem Same.rank_eq {p q : S -> Prop} (h : Same p q) (A : Tensor Real X) :
    (flatten p A).rank = (flatten q A).rank := by
  rcases h with h | h
  next =>
    subst q
    rfl
  next =>
    refine le_antisymm (flip_le h A) (flip_le (fun s => ?_) A)
    specialize h s
    tauto

variable [Fintype T]

/-- The price ignores the order of the direct summands. -/
theorem direct_comm_price (hc : Proper c) (w : T -> Real) (A : Tensor Real X)
    (B : Tensor Real Y) : price c w (direct A B) = price c w (direct B A) := by
  classical
  rw [direct_price c w hc, direct_price c w hc]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

private theorem log_pair {a b : Real} (ha : 0 <= a) (h : a <= b) :
    Real.log (a + b) <= Real.log b + Real.log 2 := by
  rcases eq_or_lt_of_le (ha.trans h) with hb | hb
  next =>
    have za := le_antisymm (h.trans hb.ge) ha
    rw [za, <- hb, add_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  next =>
    rw [<- Real.log_mul hb.ne' (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)

open Classical in
private theorem sum_bound (hc : Proper c) (hw : forall t, 0 <= w t)
    (A : Tensor Real X) (B : Tensor Real Y)
    (h : forall t, 0 < w t -> (flatten (c t) A).rank <= (flatten (c t) B).rank) :
    price c w (direct A B) <= price c w B + Finset.univ.sum w * Real.log 2 := by
  classical
  rw [direct_price c w hc, price, Finset.sum_mul, <- Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rcases eq_or_lt_of_le (hw t) with hz | ht
  next =>
    simp [<- hz]
  next =>
    rw [<- mul_add]
    exact mul_le_mul_of_nonneg_left
      (log_pair (Nat.cast_nonneg _) (Nat.cast_le.mpr (h t ht))) ht.le

/-- Alignment suffices on all real tensors, with no nonvanishing assumption.
For zero ranks use the log convention of price. -/
theorem Aligned.bound (h : Aligned c w) (hc : Proper c) (hw : forall t, 0 <= w t)
    (A : Tensor Real X) (B : Tensor Real Y) :
    price c w (direct A B) <=
      max (price c w A) (price c w B) + Finset.univ.sum w * Real.log 2 := by
  classical
  by_cases dom : forall t, 0 < w t -> (flatten (c t) A).rank <= (flatten (c t) B).rank
  next =>
    exact (sum_bound hc hw A B dom).trans (add_le_add_left (le_max_right _ _) _)
  next =>
    push Not at dom
    let i := dom.choose
    have hi := dom.choose_spec
    rw [direct_comm_price hc]
    refine le_trans (sum_bound hc hw B A ?_) (add_le_add_left (le_max_left _ _) _)
    intro t ht
    rw [(h t i ht hi.1).rank_eq A, (h t i ht hi.1).rank_eq B]
    exact hi.2.le

open Classical in
private theorem gain (hc : Proper c) (hw : forall t, 0 <= w t)
    {A B : S -> Prop} (ha : Exists A) (hb : Exists B) {d : Nat} (hd : 0 < d)
    (i : T) (na : Not (Separates (c i) A)) (sb : Separates (c i) B) :
    w i * Real.log d <=
      price c w (direct (label A d) (label B d)) - price c w (label A d) := by
  classical
  rw [direct_price c w hc, price, <- Finset.sum_sub_distrib]
  have inner (t : T) : 0 <=
      w t * Real.log (((flatten (c t) (label A d)).rank : Real) +
        (flatten (c t) (label B d)).rank) -
      w t * Real.log (flatten (c t) (label A d)).rank := by
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_left _ (hw t)
    apply Real.log_le_log
    next =>
      rw [label_rank ha hd]
      split <;> positivity
    next => exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum (fun t _ => inner t) (Finset.mem_univ i))
  rw [label_rank ha hd, label_rank hb hd, ite_eq_right na, ite_eq_left sb,
    Nat.cast_one, Real.log_one, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (le_add_of_nonneg_left (by norm_num))) (hw i)

open Classical in
/-- Each inequivalent pair forces an excess of at least its smaller
weight times log d over the larger summand price. All other cuts are retained. -/
theorem pair_excess (hc : Proper c) (hw : forall t, 0 <= w t)
    {i j : T} (hne : Not (Same (c i) (c j))) :
    Exists fun A => Exists fun B => forall d : Nat, 0 < d ->
      max (price c w (label A d)) (price c w (label B d)) +
        min (w i) (w j) * Real.log d <=
      price c w (direct (label A d) (label B d)) := by
  classical
  have exA := witness (hc i).1 (hc i).2 hne
  let A := exA.choose
  have hA := exA.choose_spec
  have exB := witness (hc j).1 (hc j).2 (fun h => hne h.symm)
  let B := exB.choose
  have hB := exB.choose_spec
  have ha : Exists A := Exists.intro _ hA.1.1.choose_spec.2
  have hb : Exists B := Exists.intro _ hB.1.1.choose_spec.2
  refine Exists.intro A (Exists.intro B ?_)
  intro d hd
  have hl : 0 <= Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have ga := gain hc hw ha hb hd j hA.2 hB.1
  have gb := gain hc hw hb ha hd i hB.2 hA.1
  rw [direct_comm_price hc] at gb
  rw [<- max_add_add_right]
  apply max_le
  next =>
    rw [add_comm, <- le_sub_iff_add_le]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hl).trans ga
  next =>
    rw [add_comm, <- le_sub_iff_add_le]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hl).trans gb

/-- A uniform bound over all finite real tensors with small finite alphabets. -/
def MaximumLaw (c : T -> S -> Prop) (w : T -> Real) (K : Real) : Prop :=
  forall {U V : S -> Type} [forall s, Fintype (U s)] [forall s, Fintype (V s)]
    (A : Tensor Real U) (B : Tensor Real V),
    price c w (direct A B) <= max (price c w A) (price c w B) + K

/-- No fixed additive allowance compensates for incompatible cuts. -/
theorem MaximumLaw.aligned {K : Real} (law : MaximumLaw c w K) (hc : Proper c)
    (hw : forall t, 0 <= w t) : Aligned c w := by
  classical
  intro i j hi hj
  by_contra hne
  have ex := pair_excess hc hw hne
  let A := ex.choose
  let B := ex.choose_spec.choose
  let m := min (w i) (w j)
  have hm : 0 < m := lt_min hi hj
  have large := exists_nat_gt (Real.exp (K / m))
  let d := large.choose
  have hd : Real.exp (K / m) < d := large.choose_spec
  have dp : 0 < d := by exact_mod_cast (Real.exp_pos _).trans hd
  have h := Real.log_lt_log (Real.exp_pos _) hd
  rw [Real.log_exp, div_eq_mul_inv] at h
  have high := mul_lt_mul_of_pos_right h hm
  rw [mul_assoc, inv_mul_eq_div, div_self hm.ne', mul_one, mul_comm (Real.log _)] at high
  have both := (ex.choose_spec.choose_spec d dp).trans (law (label A d) (label B d))
  exact (not_le_of_gt high) (le_of_add_le_add_left both)

/-- Even a doubled one-symbol label forces the full cost of one bit per
unit of cut mass. This also covers empty cut families. -/
theorem MaximumLaw.minimum {K : Real} (law : MaximumLaw c w K) (hc : Proper c) :
    Finset.univ.sum w * Real.log 2 <= K := by
  classical
  suffices test : forall P : S -> Prop, (forall _ : T, Exists P) ->
      Finset.univ.sum w * Real.log 2 <= K from
    test (fun _ => True) (fun t => Exists.intro (Classical.choice (hc t).1).val trivial)
  intro P reader
  have one (t : T) : (flatten (c t) (label P 1)).rank = 1 := by
    rw [label_rank (reader t) (show 0 < 1 by decide)]
    simp
  have h := law (label P 1) (label P 1)
  rw [direct_price c w hc, max_self, price] at h
  simp only [one, Nat.cast_one, Real.log_one, mul_zero, Finset.sum_const_zero,
    zero_add, one_add_one_eq_two] at h
  rw [Finset.sum_mul]
  exact h

/-- Sharp test for a direct-sum maximum bound on finite real tensors.
Incompatible positive cuts rule out every fixed K. Otherwise the stated
threshold is attained, including when all weights vanish. -/
theorem maximum_iff (hc : Proper c) (hw : forall t, 0 <= w t) (K : Real) :
    MaximumLaw c w K <-> And (Aligned c w) (Finset.univ.sum w * Real.log 2 <= K) := by
  constructor
  next => exact fun h => And.intro (h.aligned hc hw) (h.minimum hc)
  next =>
    intro h U V u v A B
    exact (h.1.bound hc hw A B).trans (add_le_add_right h.2 _)

end WeightedCut

end TensorGeometry

end
