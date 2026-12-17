/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExteriorDegree
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MarkedContraction

/-!
# Convexity for one moving tensor index

Use the two adjacent exterior degrees to bound the interpolation deficit
by one ambient scale, uniformly over the marked dimension. Tensor
squaring at the same three placements removes this additive cost.
The bound transfers to a whole fiber moving together. No injectivity
or positive separation of the sites is required.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open Exterior

universe u v w t

variable {S : Type u} {I : Type t} {A : I -> Type v} {F : Type w}
    [Fintype S] [Field F]

section Algebra

variable (f : RingHom (Classes.{u, v, w} S F) NNReal)

private theorem price_mono (hf : Monotone f) {z : Classes.{u, v, w} S F} (hz : 1 <= z) :
    0 < (f z : Real) := by
  have h := hf hz
  rw [map_one] at h
  exact zero_lt_one.trans_le (NNReal.one_le_coe.mpr h)

/-- Prices add when both factors dominate the unit. -/
theorem bitPrice_mul (hf : Monotone f) (a : Real) {b c : Classes.{u, v, w} S F}
    (hb : 1 <= b) (hc : 1 <= c) :
    bitPrice f a (b*c) = bitPrice f a b + bitPrice f a c := by
  rw [bitPrice, map_mul, NNReal.coe_mul,
    Real.log_mul (price_mono f hf hb).ne' (price_mono f hf hc).ne', mul_add]
  rfl

/-- The two summands may be different. One scale pays for their direct sum. -/
theorem bitPrice_le_max (hf : Monotone f) {a : Real} (ha : 0 <= a)
    {b c z : Classes.{u, v, w} S F} (hz : 1 <= z) (h : z <= b+c) :
    bitPrice f a z <= max (bitPrice f a b) (bitPrice f a c) + a := by
  have two := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
  have upper := NNReal.coe_le_coe.mpr (hf h)
  rw [map_add, NNReal.coe_add] at upper
  have bound (v : Classes.{u, v, w} S F) (hv : (f z : Real) <= 2*(f v : Real)) :
      bitPrice f a z <= bitPrice f a v + a := by
    have pos := price_mono f hf hz
    have pv : 0 < (f v : Real) := by linarith only [pos, hv]
    have e := Real.log_le_log pos hv
    rw [Real.log_mul (by linarith : Not ((2 : Real) = 0)) pv.ne'] at e
    have w := mul_le_mul_of_nonneg_left e (div_nonneg ha two.le)
    rw [mul_add, show a / Real.log 2 * Real.log 2 = a from
      ((div_eq_iff two.ne').mp rfl).symm, add_comm] at w
    exact w
  rcases le_total (f b : Real) (f c : Real) with left | right
  case inl =>
    exact (bound c (by linarith only [upper, left])).trans
      (add_le_add (le_max_right _ _) le_rfl)
  case inr =>
    exact (bound b (by linarith only [upper, right])).trans
      (add_le_add (le_max_left _ _) le_rfl)

end Algebra

variable [Fintype I] [forall i, Fintype (A i)] [Nonempty S]
    (f : RingHom (Classes.{u, max v t, w} S F) NNReal)

/-- Transport for just the marked index, in natural logarithmic units. -/
theorem price_one_move (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (hne : Not (T = 0)) (x y : I -> S) (i : I)
    (same : forall j, Not (j = i) -> x j = y j) :
    |bitPrice f a (atSites T x) - bitPrice f a (atSites T y)| <=
      wireDist f a (x i) (y i) / Real.log 2 * Real.log (Fintype.card (A i)) := by
  have h := price_transport f hf ha T hne x y
  rw [Finset.sum_eq_single i (fun j _ ne => by
    rw [same j ne, show wireDist f a (y j) (y j) = 0 from
      (wirePseudoMetric f hf ha).dist_self _, zero_mul]) (by simp)] at h
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact h

/-- Tensor squaring preserves the location of every index and doubles
    the price for any fixed placement. -/
theorem bitPrice_tensor_square (hf : Monotone f) (a : Real)
    (T : Tensor F A) (hne : Not (T = 0)) (x : I -> S) :
    bitPrice f a (atSites (tensor T T) x) =
      bitPrice f a (atSites T x) + bitPrice f a (atSites T x) := by
  have pos := one_le_atSites T x hne
  rw [<- bitPrice_mul f hf a pos pos]
  exact congrArg (bitPrice f a) (regroup_mul x (ofTensor T) (ofTensor T))

open Classical in
/-- Price the actual exterior restriction for any degree below the width.
    The two distances on the right are still independent. -/
theorem marked_budget (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (hne : Not (T = 0)) (x r y : I -> S) (i : I)
    (hx : forall j, Not (j = i) -> x j = y j) (hr : forall j, Not (j = i) -> r j = y j)
    {k : Nat} (hi : k < Fintype.card (A i)) :
    let w := fun j => Real.log ((Fintype.card (A i)).choose j)
    let d := fun (p q : I -> S) => wireDist f a (p i) (q i) / Real.log 2
    bitPrice f a (atSites T y) + d x r * w k <=
      max (bitPrice f a (atSites T x) + d y x * w (k+1) + d y r * w k)
        (bitPrice f a (atSites T r) + d y r * w (k-1) + d y x * w k) + a := by
  intro w d
  let order := Fintype.equivFin (A i)
  let : LinearOrder (A i) := LinearOrder.lift' order order.injective
  let W := fun (p q : I -> S) {l : Nat} (z : Level (A i) l) =>
    ofTensor (pairWire F (p i) (q i) (ULift.up.{t} z))
  have val (p q : I -> S) {l : Nat} (z : Level (A i) l) :
      bitPrice f a (W p q z) = d p q * w l := by
    have e := bitPrice_shared f hf a (fun s => Or (s = p i) (s = q i))
      (p i) (Or.inl rfl) (ULift.up.{t} z)
    rw [Fintype.card_ulift, card_level] at e
    rw [show d p q = wireDist f a (p i) (q i) / Real.log 2 from rfl,
      div_mul_eq_mul_div, mul_div_assoc]
    exact e
  have unit (p q : I -> S) {l : Nat} (z : Level (A i) l) : 1 <= W p q z :=
    one_le_shared F (fun s => Or (s = p i) (s = q i)) (p i) (Or.inl rfl) (ULift.up.{t} z)
  have get (l : Nat) (hl : l <= Fintype.card (A i)) : Nonempty (Level (A i) l) := by
    apply Fintype.card_pos_iff.mp
    rw [card_level]
    exact Nat.choose_pos hl
  let u := Classical.choice (get (k+1) hi)
  let v := Classical.choice (get (k-1) (by omega))
  let b := Classical.choice (get k hi.le)
  have pos (p : I -> S) := one_le_atSites T p hne
  have prod (p q : I -> S) {l : Nat} (z : Level (A i) l) :
      1 <= atSites T p * W q p z := by
    simpa only [one_mul] using mulMono (pos p) (unit q p z)
  have step : atSites T y * W x r b <=
      atSites T x * W y x u * W y r b + atSites T r * W y r v * W y x b :=
    Restricts.marked_exterior T x r y i hx hr k u v b
  have lhs : 1 <= atSites T y * W x r b := by
    simpa only [one_mul] using mulMono (pos y) (unit x r b)
  have e := bitPrice_le_max f hf ha lhs step
  rw [bitPrice_mul f hf a (pos y) (unit x r b),
    bitPrice_mul f hf a (prod x y u) (unit y r b),
    bitPrice_mul f hf a (prod r y v) (unit y x b),
    bitPrice_mul f hf a (pos x) (unit y x u),
    bitPrice_mul f hf a (pos r) (unit y r v),
    val x r b, val y x u, val y r b, val y r v, val y x b] at e
  exact e

private theorem linear_budget {A B Z U L R t D a : Real}
    (hu : 0 < U) (hl : 0 < L) (hr : 0 < R)
    (bounds : max (B + (1 - t) * D * Real.log (U / R)) (A + t * D * Real.log (L / R)) <=
      (1 - t) * A + t * B)
    (step : Z + D * Real.log R <=
      max (B + (1 - t) * D * Real.log U + t * D * Real.log R)
        (A + t * D * Real.log L + (1 - t) * D * Real.log R) + a) :
    Z <= (1 - t) * A + t * B + a := by
  rw [Real.log_div hu.ne' hr.ne', Real.log_div hl.ne' hr.ne'] at bounds
  have pair := max_le_iff.mp bounds
  rcases max_choice (B + (1 - t) * D * Real.log U + t * D * Real.log R)
      (A + t * D * Real.log L + (1 - t) * D * Real.log R) with b | c
  case inl =>
    rw [b] at step
    linarith only [step, pair.1]
  case inr =>
    rw [c] at step
    linarith only [step, pair.2]

/-- A dimension-independent estimate with the sum cost fully included.
    Only one index moves from its site under r to its site under x.
    At y it lies a fraction s of the way along that segment. -/
theorem finite_interpolation (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (hne : Not (T = 0)) (x r y : I -> S) (i : I)
    (hx : forall j, Not (j = i) -> x j = y j) (hr : forall j, Not (j = i) -> r j = y j)
    {s : Real} (hs : 0 <= s) (hs' : s <= 1)
    (dx : wireDist f a (y i) (x i) = (1-s) * wireDist f a (x i) (r i))
    (dr : wireDist f a (y i) (r i) = s * wireDist f a (x i) (r i)) :
    bitPrice f a (atSites T y) <=
      (1 - s) * bitPrice f a (atSites T r) + s * bitPrice f a (atSites T x) + a := by
  let d := wireDist f a (x i) (r i)
  let D := d / Real.log 2
  let Q := Fintype.card (A i)
  have dn : 0 <= d :=
    (labelPrice_bounds f hf ha (fun u => Or (u = x i) (u = r i)) (x i) (Or.inl rfl)).1
  have nonneg : 0 <= D := div_nonneg dn (Real.log_nonneg one_le_two)
  have ex : wireDist f a (y i) (x i) / Real.log 2 = (1-s)*D := by
    rw [dx, mul_div_assoc]
  have er : wireDist f a (y i) (r i) / Real.log 2 = s*D := by
    rw [dr, mul_div_assoc]
  by_cases good : And (2 <= Q) (0 < D)
  case neg =>
    have z : D * Real.log Q = 0 := by
      by_cases eq : D = 0
      case pos => rw [eq, zero_mul]
      case neg =>
        have low : Q < 2 := lt_of_not_ge (fun h => good (And.intro h (lt_of_le_of_ne
          nonneg (Ne.symm eq))))
        rcases (show Or (Q = 0) (Q = 1) by omega) with e | e
        case inl => rw [e, Nat.cast_zero, Real.log_zero, mul_zero]
        case inr => rw [e, Nat.cast_one, Real.log_one, mul_zero]
    have xb := price_one_move f hf ha T hne y x i (fun j ne => (hx j ne).symm)
    have rb := price_one_move f hf ha T hne y r i (fun j ne => (hr j ne).symm)
    rw [ex, mul_assoc, z, mul_zero, abs_nonpos_iff, sub_eq_zero] at xb
    rw [er, mul_assoc, z, mul_zero, abs_nonpos_iff, sub_eq_zero] at rb
    rw [<- xb, <- rb]
    linarith only [ha]
  case pos =>
    have travel := price_one_move f hf ha T hne r x i
      (fun j ne => (hr j ne).trans (hx j ne).symm)
    have sym : wireDist f a (r i) (x i) = d := (wirePseudoMetric f hf ha).dist_comm _ _
    rw [sym] at travel
    let k := degree Q (Real.exp
      ((bitPrice f a (atSites T r) - bitPrice f a (atSites T x)) / D))
    have b := balanced_routes good.1 good.2 travel
    have hi : k < Q := b.2.1
    have step := marked_budget f hf ha T hne x r y i hx hr hi
    dsimp only at step
    rw [ex, er] at step
    have pos (l : Nat) (h : l <= Q) : 0 < (Q.choose l : Real) :=
      Nat.cast_pos.mpr (Nat.choose_pos h)
    exact linear_budget (pos _ hi) (pos (k-1) (by omega)) (pos _ hi.le)
      (b.2.2 s hs hs') step

omit [Fintype I] [forall i, Fintype (A i)] in
private theorem square_nonzero (T : Tensor F A) (hne : Not (T = 0)) :
    Not (tensor T T = 0) := by
  intro h
  apply hne
  funext b
  have zero : T b * T b = 0 := congrFun h (fun j => (b j, b j))
  exact (mul_eq_zero.mp zero).elim id id

/-- One moving index gives a convex price along a segment of the
    spectral pseudometric. The point and all background indices stay
    fixed. Arbitrary collisions, zero distances and both endpoints
    are included. -/
theorem index_convexity (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (hne : Not (T = 0)) (x r y : I -> S) (i : I)
    (hx : forall j, Not (j = i) -> x j = y j) (hr : forall j, Not (j = i) -> r j = y j)
    {s : Real} (hs : 0 <= s) (hs' : s <= 1)
    (dx : wireDist f a (y i) (x i) = (1-s) * wireDist f a (x i) (r i))
    (dr : wireDist f a (y i) (r i) = s * wireDist f a (x i) (r i)) :
    bitPrice f a (atSites T y) <=
      (1 - s) * bitPrice f a (atSites T r) + s * bitPrice f a (atSites T x) := by
  have bound (n : Nat) : forall (B : I -> Type v) [forall j, Fintype (B j)]
      (U : Tensor F B), Not (U = 0) ->
      (2 : Real)^n * (bitPrice f a (atSites U y) -
        ((1 - s) * bitPrice f a (atSites U r) + s * bitPrice f a (atSites U x))) <= a := by
    induction n with
    | zero =>
      intro B _ U h
      rw [pow_zero, one_mul, sub_le_iff_le_add, add_comm a]
      exact finite_interpolation f hf ha U h x r y i hx hr hs hs' dx dr
    | succ n ih =>
      intro B _ U h
      have e := ih _ (tensor U U) (square_nonzero U h)
      rw [bitPrice_tensor_square f hf a U h y, bitPrice_tensor_square f hf a U h r,
        bitPrice_tensor_square f hf a U h x] at e
      rw [pow_succ]
      linarith only [e]
  apply le_of_not_gt
  intro bad
  have gap := sub_pos.mpr bad
  let g := bitPrice f a (atSites T y) -
    ((1 - s) * bitPrice f a (atSites T r) + s * bitPrice f a (atSites T x))
  have n := pow_unbounded_of_one_lt (a / g) (show (1 : Real) < 2 from one_lt_two)
  have v := mul_lt_mul_of_pos_right n.choose_spec gap
  rw [show a / g * g = a from ((div_eq_iff gap.ne').mp rfl).symm] at v
  exact v.not_ge (bound n.choose A T hne)

open Classical in
/-- A whole fiber of indices may take one common endpoint decision.
    All other fibers keep their placements. This does not require an
    independence assumption on the tensor entries. -/
theorem grouped_index_convexity (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (hne : Not (T = 0)) {J : Type t} [Finite J]
    (g : I -> J) (x r y : J -> S) (i : J)
    (hx : forall j, Not (j = i) -> x j = y j) (hr : forall j, Not (j = i) -> r j = y j)
    {s : Real} (hs : 0 <= s) (hs' : s <= 1)
    (dx : wireDist f a (y i) (x i) = (1-s) * wireDist f a (x i) (r i))
    (dr : wireDist f a (y i) (r i) = s * wireDist f a (x i) (r i)) :
    bitPrice f a (atSites T (fun j => y (g j))) <=
      (1 - s) * bitPrice f a (atSites T (fun j => r (g j))) +
        s * bitPrice f a (atSites T (fun j => x (g j))) := by
  let : Fintype J := Fintype.ofFinite J
  have h := index_convexity f hf ha (placed T g) (mt (placed_zero_iff T g).mp hne)
    x r y i hx hr hs hs' dx dr
  rw [<- regroup_atSites T g y, <- regroup_atSites T g r, <- regroup_atSites T g x]
  exact h

/-- Move every coordinate selected by a predicate along the same segment.
    Both the unselected coordinates and their placements may be arbitrary.
    The selected set may be empty. -/
theorem common_segment (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (hne : Not (T = 0)) (w : I -> S)
    (p : I -> Prop) [DecidablePred p] (x r y : S)
    {s : Real} (hs : 0 <= s) (hs' : s <= 1)
    (dx : wireDist f a y x = (1-s) * wireDist f a x r)
    (dr : wireDist f a y r = s * wireDist f a x r) :
    let cost := fun z => bitPrice f a (atSites T (fun j => if p j then z else w j))
    cost y <= (1-s)*cost r + s*cost x := by
  intro cost
  let g := fun j => if p j then (none : Option I) else some j
  let place := fun z => fun k : Option I => Option.elim k z w
  have same (z : S) (j : Option I) (h : Not (j = none)) : place z j = place y j := by
    cases j with
    | none => exact False.elim (h rfl)
    | some _ => rfl
  have eq (z : S) : (fun j => place z (g j)) = (fun j => if p j then z else w j) := by
    funext j
    unfold g
    split <;> rfl
  have h := grouped_index_convexity f hf ha T hne g (place x) (place r) (place y)
    none (same x) (same r) hs hs' dx dr
  rw [eq x, eq r, eq y] at h
  exact h

end TensorGeometry.Classes

end
