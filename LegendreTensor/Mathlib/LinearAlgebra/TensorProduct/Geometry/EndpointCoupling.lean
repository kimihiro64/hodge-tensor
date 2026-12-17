/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.EndpointSplit

/-!
# Coupling one endpoint choice to an arbitrary finite law

Replace an independent decision by a prescribed bit of the same sample
that determines the other positions. Follow one child per split, keeping
upper estimates for all samples. At each fixed depth the additive loss
disappears by squaring. The residual range tends to zero with depth.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w t h

variable {W : Type h} [Fintype W] (m : W -> Real) (b : W -> Bool)

/-- Expectation on the common sample space. -/
def endpointMean (X : W -> Real) : Real :=
  Finset.univ.sum fun j => m j * X j

/-- Use the same sample for the endpoint decision and the table entry. -/
def coupledMean (X Y : W -> Real) : Real :=
  endpointMean m (fun j => if b j then X j else Y j)

private theorem endpoint_mono (pos : forall j, 0 <= m j) {X Y : W -> Real}
    (le : forall j, X j <= Y j) : endpointMean m X <= endpointMean m Y :=
  Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (le j) (pos j))

private theorem endpoint_shift (one : Finset.univ.sum m = 1) (X : W -> Real) (o : Real) :
    endpointMean m (fun j => X j + o) = endpointMean m X + o := by
  unfold endpointMean
  simp only [mul_add, Finset.sum_add_distrib, <- Finset.sum_mul, one, one_mul]

private theorem mean_double (X Y : W -> Real) :
    coupledMean m b (fun j => 2 * X j) (fun j => 2 * Y j) = 2 * coupledMean m b X Y := by
  unfold coupledMean endpointMean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  split <;> exact mul_left_comm _ _ _

/-- The exact range penalty for treating one bit as independent.
    The bound does not involve the number of other decisions. -/
theorem endpoint_covariance (pos : forall j, 0 <= m j) (one : Finset.univ.sum m = 1)
    {s : Real} (hs : 0 <= s) (ht : s <= 1)
    (mass : endpointMean m (fun j => if b j then 1 else 0) = s)
    {X Y : W -> Real} {l u : Real}
    (range : forall j, And (l <= Y j - X j) (Y j - X j <= u)) :
    s * endpointMean m X + (1-s) * endpointMean m Y <=
      coupledMean m b X Y + s * (1-s) * (u-l) := by
  let e := fun j => if b j then (1 : Real) else 0
  let c := (1-s)*u + s*l
  have point (j : W) : s * X j + (1-s) * Y j <=
      (if b j then X j else Y j) + c * e j - s*l := by
    unfold e c
    split
    case isTrue =>
      linarith only [mul_le_mul_of_nonneg_left (range j).2 (sub_nonneg.mpr ht)]
    case isFalse =>
      linarith only [mul_le_mul_of_nonneg_left (range j).1 hs]
  have h : s * endpointMean m X + (1-s) * endpointMean m Y <=
      coupledMean m b X Y + c * endpointMean m e - (s*l) * Finset.univ.sum m := by
    unfold coupledMean endpointMean
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      <- Finset.sum_add_distrib, <- Finset.sum_add_distrib, <- Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    have t := mul_le_mul_of_nonneg_left (point j) (pos j)
    linarith only [t]
  change endpointMean m e = s at mass
  rw [one, mass] at h
  unfold c at h
  linarith only [h]

private theorem nonpos_of_pow {x a : Real} (bound : forall n : Nat, 2^n * x <= a) :
    x <= 0 := by
  apply le_of_not_gt
  intro gap
  have n := pow_unbounded_of_one_lt (a / x) (show (1 : Real) < 2 from one_lt_two)
  have v := mul_lt_mul_of_pos_right n.choose_spec gap
  rw [show a / x * x = a from ((div_eq_iff gap.ne').mp rfl).symm] at v
  exact v.not_ge (bound n.choose)

private theorem clip_depth
    (pos : forall j, 0 <= m j) (one : Finset.univ.sum m = 1)
    {s : Real} (hs : 0 <= s) (ht : s <= 1)
    (mass : endpointMean m (fun j => if b j then 1 else 0) = s)
    (P : Real -> (W -> Real) -> (W -> Real) -> Prop) (a : Real)
    (ind : forall v X Y, P v X Y ->
      v <= s * endpointMean m X + (1-s) * endpointMean m Y)
    (clip : forall v X Y, P v X Y -> forall c : Real,
      Or (P (v-a) X (fun j => min (Y j) (X j+c)))
        (P (v-a) (fun j => min (X j) (Y j-c)) Y))
    (n : Nat) {v l u : Real} {X Y : W -> Real} (ok : P v X Y)
    (range : forall j, And (l <= Y j - X j) (Y j - X j <= u)) :
    2^n * (v - coupledMean m b X Y - (n : Real)*a) <= s * (1-s) * (u-l) := by
  induction n generalizing v l u X Y with
  | zero =>
    have g := (ind v X Y ok).trans (endpoint_covariance m b pos one hs ht mass range)
    rw [pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero]
    linarith only [g]
  | succ n ih =>
    let c := (l+u)/2
    have down {X' Y' : W -> Real} (hx : forall j, X' j <= X j)
        (hy : forall j, Y' j <= Y j) :
        2^n * coupledMean m b X' Y' <= 2^n * coupledMean m b X Y := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
      apply endpoint_mono m pos
      intro j
      split
      case isTrue => exact hx j
      case isFalse => exact hy j
    rw [pow_succ, Nat.cast_succ]
    rcases clip v X Y ok c with left | right
    case inl =>
      let L := fun j => min (Y j) (X j + c)
      have r (j) : And (l <= L j - X j) (L j - X j <= c) := by
        have t := range j
        unfold L c
        rcases min_choice (Y j) (X j + (l+u)/2) with e | e
        case inl =>
          have h := min_le_right (Y j) (X j + (l+u)/2)
          rw [e] at h
          rw [e]
          constructor <;> linarith only [t.1, h]
        case inr => rw [e]; constructor <;> linarith only [t.1, t.2]
      have e := ih left r
      have h := down (X' := X) (Y' := L) (fun _ => le_rfl) (fun _ => min_le_left _ _)
      change 2^n * (v-a - coupledMean m b X L - (n : Real)*a) <= s * (1-s) * (c-l) at e
      unfold c at e
      linarith only [e, h]
    case inr =>
      let R := fun j => min (X j) (Y j - c)
      have r (j) : And (c <= Y j - R j) (Y j - R j <= u) := by
        have t := range j
        unfold R c
        rcases min_choice (X j) (Y j - (l+u)/2) with e | e
        case inl =>
          have h := min_le_right (X j) (Y j - (l+u)/2)
          rw [e] at h
          rw [e]
          constructor <;> linarith only [t.2, h]
        case inr => rw [e]; constructor <;> linarith only [t.1, t.2]
      have e := ih right r
      have h := down (X' := R) (Y' := Y) (fun _ => min_le_left _ _) (fun _ => le_rfl)
      change 2^n * (v-a - coupledMean m b R Y - (n : Real)*a) <= s * (1-s) * (u-c) at e
      unfold c at e
      linarith only [e, h]

/-- For any family of feasible tables, a uniform clipping cost and
    closure under doubling suffice to remove independence entirely.
    No assumption about the sign or size of the individual entries
    is needed. -/
theorem coupled_of_clip
    (pos : forall j, 0 <= m j) (one : Finset.univ.sum m = 1)
    {s : Real} (hs : 0 <= s) (ht : s <= 1)
    (mass : endpointMean m (fun j => if b j then 1 else 0) = s)
    (P : Real -> (W -> Real) -> (W -> Real) -> Prop) (a : Real)
    (ind : forall v X Y, P v X Y ->
      v <= s * endpointMean m X + (1-s) * endpointMean m Y)
    (clip : forall v X Y, P v X Y -> forall c : Real,
      Or (P (v-a) X (fun j => min (Y j) (X j+c)))
        (P (v-a) (fun j => min (X j) (Y j-c)) Y))
    (double : forall v X Y, P v X Y -> P (2*v) (fun j => 2*X j) (fun j => 2*Y j))
    {v : Real} {X Y : W -> Real} (ok : P v X Y) :
    v <= coupledMean m b X Y := by
  let D := Finset.univ.sum fun j => |Y j - X j|
  have span (j : W) : And (-D <= Y j - X j) (Y j - X j <= D) :=
    abs_le.mp (Finset.single_le_sum (f := fun i => |Y i - X i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j))
  rw [<- sub_nonpos]
  apply nonpos_of_pow (a := s * (1-s) * (D - -D))
  intro n
  have grow (k : Nat) : forall (v l u : Real) (X Y : W -> Real), P v X Y ->
      (forall j, And (l <= Y j - X j) (Y j - X j <= u)) ->
      2^k * (2^n * (v - coupledMean m b X Y) - s * (1-s) * (u-l)) <=
        2^n * ((n : Real)*a) := by
    induction k with
    | zero =>
      intro v l u X Y h r
      rw [pow_zero, one_mul]
      linarith only [clip_depth m b pos one hs ht mass P a ind clip n h r]
    | succ k ih =>
      intro v l u X Y h r
      have e := ih _ (2*l) (2*u) _ _ (double v X Y h) (fun j => by
        constructor <;> linarith only [(r j).1, (r j).2])
      rw [mean_double] at e
      rw [pow_succ]
      linarith only [e]
  exact sub_nonpos.mp (nonpos_of_pow (fun k => grow k v _ _ X Y ok span))

variable {S : Type u} {I : Type t} {F : Type w} [Fintype S] [Nonempty S]
    [Fintype I] [Field F] (f : RingHom (Classes.{u, max v t, w} S F) NNReal)

/-- Feasibility of a central lower price and two tables of upper prices
    with one witness tensor and one offset. -/
def coversPair (a : Real) (z : I -> S) (p q : W -> I -> S)
    (v : Real) (X Y : W -> Real) : Prop :=
  Exists fun T : Presentation.{t, max v t, w} I F => Exists fun o : Real =>
    And (Not (T.coeff = 0)) (And (v + o <= bitPrice f a (atSites T.coeff z))
      (forall j, And (bitPrice f a (atSites T.coeff (p j)) <= X j + o)
        (bitPrice f a (atSites T.coeff (q j)) <= Y j + o)))

omit [Fintype W] in
private theorem covered_double (hf : Monotone f) (a : Real) (z : I -> S)
    (p q : W -> I -> S) (v : Real) (X Y : W -> Real) (h : coversPair f a z p q v X Y) :
    coversPair f a z p q (2*v) (fun j => 2*X j) (fun j => 2*Y j) := by
  let T := h.choose
  let o := h.choose_spec.choose
  have e := h.choose_spec.choose_spec
  have nz : Not (T.coeff = 0) := e.1
  refine Exists.intro (T.prod T) (Exists.intro (2*o) (And.intro ?_ (And.intro ?_ ?_)))
  case refine_1 =>
    intro bad
    apply nz
    funext b
    have h0 : T.coeff b * T.coeff b = 0 := congrFun bad (fun j => (b j, b j))
    exact (mul_eq_zero.mp h0).elim id id
  case refine_2 =>
    have center : v + o <= bitPrice f a (atSites T.coeff z) := e.2.1
    change 2*v + 2*o <= bitPrice f a (atSites (tensor T.coeff T.coeff) z)
    rw [bitPrice_tensor_square f hf a _ nz]
    linarith only [center]
  case refine_3 =>
    intro j
    have le : And (bitPrice f a (atSites T.coeff (p j)) <= X j + o)
        (bitPrice f a (atSites T.coeff (q j)) <= Y j + o) := e.2.2 j
    change And (bitPrice f a (atSites (tensor T.coeff T.coeff) (p j)) <= 2*X j + 2*o)
      (bitPrice f a (atSites (tensor T.coeff T.coeff) (q j)) <= 2*Y j + 2*o)
    rw [bitPrice_tensor_square f hf a _ nz, bitPrice_tensor_square f hf a _ nz]
    constructor <;> linarith only [le.1, le.2]

omit [Fintype W] in
private theorem clip_cover (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (z : I -> S) (p q : W -> I -> S) (i j k : I)
    (same : forall t l, Not (l = i) -> p t l = q t l)
    (atP : forall t, p t i = z j) (atQ : forall t, q t i = z k)
    (pj : forall t, p t j = z j) (pk : forall t, p t k = z k)
    (qj : forall t, q t j = z j) (qk : forall t, q t k = z k)
    (v : Real) (X Y : W -> Real) (h : coversPair f a z p q v X Y) (c : Real) :
    Or (coversPair f a z p q (v-a) X (fun t => min (Y t) (X t+c)))
      (coversPair f a z p q (v-a) (fun t => min (X t) (Y t-c)) Y) := by
  let T := h.choose
  let o := h.choose_spec.choose
  have e := h.choose_spec.choose_spec
  have act := threshold_split f hf ha T.coeff e.1 z i j k c
  let U := act.choose
  let r := act.choose_spec.choose
  have out := act.choose_spec.choose_spec
  have cen : v-a + (o+r) <= bitPrice f a (atSites U.coeff z) := by
    have lo : v + o <= bitPrice f a (atSites T.coeff z) := e.2.1
    have hi : bitPrice f a (atSites T.coeff z) + r <= bitPrice f a (atSites U.coeff z) + a :=
      out.2.1
    linarith only [lo, hi]
  have cap (t) : And (bitPrice f a (atSites T.coeff (p t)) <= X t + o)
      (bitPrice f a (atSites T.coeff (q t)) <= Y t + o) := e.2.2 t
  have combine {x y l u d : Real} (hl : l <= x + o) (hu : u <= y + o) :
      min u (l+d) + r <= min y (x+d) + (o+r) := by
    rw [<- add_assoc, show min y (x+d) + o = min (y+o) (x+d+o) from
      (min_add_add_right _ _ _).symm]
    exact add_le_add (min_le_min hu (by linarith only [hl])) le_rfl
  rcases out.2.2 with left | right
  case inl =>
    refine Or.inl (Exists.intro U (Exists.intro (o+r) (And.intro out.1 (And.intro cen ?_))))
    intro t
    have step := left (p t) (q t) (same t)
      ((atP t).trans (pj t).symm) ((atQ t).trans (qk t).symm)
      ((qj t).trans (atP t).symm) ((pk t).trans (atQ t).symm) (by rw [atP, atQ])
    rw [<- add_assoc]
    exact And.intro (step.1.trans (add_le_add (cap t).1 le_rfl))
      (step.2.trans (combine (cap t).1 (cap t).2))
  case inr =>
    refine Or.inr (Exists.intro U (Exists.intro (o+r) (And.intro out.1 (And.intro cen ?_))))
    intro t
    have step := right (q t) (p t) (fun l ne => (same t l ne).symm)
      ((atQ t).trans (qk t).symm) ((atP t).trans (pj t).symm)
      ((pk t).trans (atQ t).symm) ((qj t).trans (atP t).symm) (by
        have sym : wireDist f a (z k) (z j) = wireDist f a (z j) (z k) :=
          (wirePseudoMetric f hf ha).dist_comm _ _
        rw [atP, atQ, sym])
    dsimp only
    rw [sub_eq_add_neg, <- add_assoc (Y t) o r]
    exact And.intro (step.2.trans (combine (cap t).2 (cap t).1))
      (step.1.trans (add_le_add (cap t).2 le_rfl))

/-- A pricing comparison uniform over all input tensors on a fixed
    list of slots. The same law and spectral point are used throughout. -/
def placementLaw (a : Real) (z : I -> S) (p : W -> I -> S) : Prop :=
  forall (A : I -> Type (max v t)) [forall i, Fintype (A i)] (T : Tensor F A),
    Not (T = 0) -> bitPrice f a (atSites T z) <=
      endpointMean m (fun j => bitPrice f a (atSites T (p j)))

/-- Add a binary choice correlated arbitrarily with all previous
    decisions. Both endpoint comparisons must be valid for every
    tensor, including the selected children. -/
theorem couple_one (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (pos : forall j, 0 <= m j) (one : Finset.univ.sum m = 1)
    {s : Real} (hs : 0 <= s) (ht : s <= 1)
    (mass : endpointMean m (fun j => if b j then 1 else 0) = s)
    (z x r : I -> S) (p q : W -> I -> S) (i j k : I)
    (hx : forall l, Not (l = i) -> x l = z l) (hr : forall l, Not (l = i) -> r l = z l)
    (dx : wireDist f a (z i) (x i) = (1-s) * wireDist f a (x i) (r i))
    (dr : wireDist f a (z i) (r i) = s * wireDist f a (x i) (r i))
    (same : forall t l, Not (l = i) -> p t l = q t l)
    (atP : forall t, p t i = z j) (atQ : forall t, q t i = z k)
    (pj : forall t, p t j = z j) (pk : forall t, p t k = z k)
    (qj : forall t, q t j = z j) (qk : forall t, q t k = z k)
    (left : placementLaw m f a x p) (right : placementLaw m f a r q) :
    placementLaw m f a z (fun t => if b t then p t else q t) := by
  have ind (v : Real) (X Y : W -> Real) (h : coversPair f a z p q v X Y) :
      v <= s * endpointMean m X + (1-s) * endpointMean m Y := by
    let T := h.choose
    let o := h.choose_spec.choose
    have e := h.choose_spec.choose_spec
    have center : v + o <= bitPrice f a (atSites T.coeff z) := e.2.1
    have xp : bitPrice f a (atSites T.coeff x) <= endpointMean m X + o := by
      rw [<- endpoint_shift m one X o]
      exact (left _ T.coeff e.1).trans (endpoint_mono m pos (fun t => (e.2.2 t).1))
    have rq : bitPrice f a (atSites T.coeff r) <= endpointMean m Y + o := by
      rw [<- endpoint_shift m one Y o]
      exact (right _ T.coeff e.1).trans (endpoint_mono m pos (fun t => (e.2.2 t).2))
    have u := index_convexity f hf ha T.coeff e.1 x r z i hx hr hs ht dx dr
    have l := mul_le_mul_of_nonneg_left xp hs
    have w := mul_le_mul_of_nonneg_left rq (sub_nonneg.mpr ht)
    linarith only [center, l, w, u]
  intro A _ T nz
  let X := fun t => bitPrice f a (atSites T (p t))
  let Y := fun t => bitPrice f a (atSites T (q t))
  have base : coversPair f a z p q (bitPrice f a (atSites T z)) X Y := by
    refine Exists.intro { alphabet := A, coeff := T } (Exists.intro 0 (And.intro nz ?_))
    simp only [add_zero, X, Y, le_refl, and_self, implies_true]
  have h := coupled_of_clip m b pos one hs ht mass _ a ind
    (clip_cover f hf ha z p q i j k same atP atQ pj pk qj qk)
    (covered_double f hf a z p q) base
  refine h.trans_eq (congrArg (endpointMean m) ?_)
  funext t
  dsimp only
  split <;> rfl

/-- Each moving slot has two fixed endpoint slots. Their locations
    can coincide and different moves can share endpoints. -/
def coordinateLaw (a : Real) (L : Finset I) (z : I -> S) (P : W -> I -> S) (i : I) : Prop :=
  Exists fun j : I => Exists fun k : I => Exists fun coin : W -> Bool => Exists fun s : Real =>
    And (Not (Membership.mem L j)) (And (Not (Membership.mem L k))
    (And (0 <= s) (And (s <= 1)
    (And (endpointMean m (fun t => if coin t then 1 else 0) = s)
    (And (wireDist f a (z i) (z j) = (1-s) * wireDist f a (z j) (z k))
    (And (wireDist f a (z i) (z k) = s * wireDist f a (z j) (z k))
      (forall t, P t i = if coin t then z j else z k)))))))

/-- Arbitrarily many coupled decisions on an existing list of slots. -/
theorem anchored_convexity (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (pos : forall j, 0 <= m j) (one : Finset.univ.sum m = 1)
    (L : Finset I) (z : I -> S) (P : W -> I -> S)
    (fixed : forall t i, Not (Membership.mem L i) -> P t i = z i)
    (moves : forall i, Membership.mem L i -> coordinateLaw m f a L z P i) :
    placementLaw m f a z P := by
  classical
  induction L using Finset.induction_on generalizing z P with
  | empty =>
    intro A _ T _
    have e : P = fun _ => z := funext (fun t => funext (fun i =>
      fixed t i (Finset.notMem_empty i)))
    rw [e, endpointMean]
    simp only [<- Finset.sum_mul, one, one_mul, le_refl]
  | @insert i L hi ih =>
    have h := moves i (Finset.mem_insert_self i L)
    let j := h.choose
    let k := h.choose_spec.choose
    let coin := h.choose_spec.choose_spec.choose
    let s := h.choose_spec.choose_spec.choose_spec.choose
    have data := h.choose_spec.choose_spec.choose_spec.choose_spec
    have jfix : Not (Membership.mem (insert i L) j) := data.1
    have kfix : Not (Membership.mem (insert i L) k) := data.2.1
    have outside {l : I} : Not (Membership.mem (insert i L) l) <->
        And (Not (l = i)) (Not (Membership.mem L l)) := by
      rw [Finset.mem_insert, not_or]
    have nj := (outside.mp jfix).1
    have nk := (outside.mp kfix).1
    let R := fun (v : S) (t : W) => Function.update (P t) i v
    let Z := fun v : S => Function.update z i v
    have lift (v : S) : placementLaw m f a (Z v) (R v) := by
      apply ih
      case fixed =>
        intro t l ne
        by_cases eq : l = i
        case pos => subst l; simp [R, Z]
        case neg => simp [R, Z, eq, fixed t l (outside.mpr (And.intro eq ne))]
      case moves =>
        intro l hl
        have ne : Not (l = i) := fun e => hi (by rw [<- e]; exact hl)
        have d := moves l (Finset.mem_insert_of_mem hl)
        let u := d.choose
        let v' := d.choose_spec.choose
        have g := d.choose_spec.choose_spec.choose_spec.choose_spec
        have hu : Not (Membership.mem (insert i L) u) := g.1
        have hv : Not (Membership.mem (insert i L) v') := g.2.1
        refine Exists.intro u (Exists.intro v' (Exists.intro d.choose_spec.choose_spec.choose
          (Exists.intro d.choose_spec.choose_spec.choose_spec.choose
            (And.intro (outside.mp hu).2
              (And.intro (outside.mp hv).2 ?_)))))
        simp only [R, Z, Function.update_of_ne ne,
          Function.update_of_ne (outside.mp hu).1,
          Function.update_of_ne (outside.mp hv).1]
        exact g.2.2
    have join : (fun t => if coin t then R (z j) t else R (z k) t) = P := by
      funext t l
      have e : P t i = if coin t then z j else z k := data.2.2.2.2.2.2.2 t
      by_cases eq : l = i
      case pos =>
        subst l
        rw [e]
        split <;> exact Function.update_self _ _ _
      case neg => split <;> exact Function.update_of_ne eq _ _
    rw [<- join]
    have g := data.2.2
    refine couple_one m coin f hf ha pos one g.1 g.2.1 g.2.2.1 z (Z (z j)) (Z (z k))
      (R (z j)) (R (z k)) i j k
      (fun _ ne => Function.update_of_ne ne _ _) (fun _ ne => Function.update_of_ne ne _ _)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (lift _) (lift _)
    all_goals simp only [Z, R, Function.update_self, Function.update_of_ne nj,
      Function.update_of_ne nk, fixed _ j jfix, fixed _ k kfix, implies_true]
    all_goals first | exact g.2.2.2.1 | exact g.2.2.2.2.1 | intro t l ne; simp [ne]

/-- Joint convexity of the nonzero tensor price for any finite law on
    all endpoint choices with the prescribed marginals. Indices that
    stay fixed may use identical endpoints. No independence, positive
    distance or distinctness of the sites is required. -/
theorem joint_convexity (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (pos : forall j, 0 <= m j) (one : Finset.univ.sum m = 1)
    {A : I -> Type v} [forall i, Fintype (A i)] (T : Tensor F A) (nz : Not (T = 0))
    (x r z : I -> S) (coin : I -> W -> Bool) (s : I -> Real)
    (hs : forall i, 0 <= s i) (ht : forall i, s i <= 1)
    (mass : forall i, endpointMean m (fun j => if coin i j then 1 else 0) = s i)
    (dx : forall i, wireDist f a (z i) (x i) = (1-s i) * wireDist f a (x i) (r i))
    (dr : forall i, wireDist f a (z i) (r i) = s i * wireDist f a (x i) (r i)) :
    bitPrice f a (atSites T z) <= endpointMean m (fun j =>
      bitPrice f a (atSites T (fun i => if coin i j then x i else r i))) := by
  classical
  let J := Prod I Bool
  let Y := fun p : J => if p.2 then x p.1 else r p.1
  let X := fun j i => if coin i j then x i else r i
  let Z := Sum.elim z Y
  let P := fun j => Sum.elim (X j) Y
  let L := Finset.univ.image (Sum.inl : I -> Sum I J)
  have fixed (j : W) (l : Sum I J) (h : Not (Membership.mem L l)) : P j l = Z l := by
    cases l with
    | inl i => exact False.elim (h (Finset.mem_image.mpr (Exists.intro i
        (And.intro (Finset.mem_univ i) rfl))))
    | inr _ => rfl
  have moves (l : Sum I J) (h : Membership.mem L l) : coordinateLaw m f a L Z P l := by
    have e := Finset.mem_image.mp h
    let i := e.choose
    rw [<- e.choose_spec.2]
    exact Exists.intro (Sum.inr (i,true)) (Exists.intro (Sum.inr (i,false))
      (Exists.intro (coin i) (Exists.intro (s i)
        (And.intro (by simp [L]) (And.intro (by simp [L]) (And.intro (hs i)
          (And.intro (ht i) (And.intro (mass i) (And.intro (dx i)
            (And.intro (dr i) (fun _ => rfl)))))))))))
  have law := anchored_convexity m f hf ha pos one L Z P fixed moves
  let pad (B : I -> Type (max v t)) [inst : forall i, Fintype (B i)] :
      forall i : Sum I J, Fintype (Sum.elim B (fun _ => PUnit.{max v t + 1}) i) := by
    intro i
    cases i with
    | inl i => exact inst i
    | inr _ => exact (inferInstance : Fintype PUnit.{max v t + 1})
  let : forall i : Sum I J, Fintype
      (Sum.elim (Bundle A id) (fun _ => PUnit.{max v t + 1}) i) := pad (Bundle A id)
  have h := law _ (padSlots J (placed T id))
    (mt (padSlots_zero_iff J _).mp (mt (placed_zero_iff T id).mp nz))
  have eq (p : I -> S) : atSites (padSlots J (placed T id)) (Sum.elim p Y) = atSites T p :=
    (atSites_pad _ p Y).trans (regroup_atSites T id p)
  simpa only [Z, P, eq, X] using h

end TensorGeometry.Classes

end
