/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.OrderPrices
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PriceDuality

/-!
# Optimal charged price of a direct sum in a fixed site order

The target is one product of shared labels. The cost is the value
of a whole direct sum at a point attaining every span, plus an affine
charge on the gaps. A single probability vector can rule out all
placements, including placements with ties. All logs are natural.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.WeightedCut

universe u v w

open Classes

variable {S : Type u} [LinearOrder S] [BoundedOrder S] [Fintype S]
    {F : Type w} [Field F] {I J : Type*} [Fintype I] [Fintype J]
    (R : I -> Finset S) (ne : forall i, (R i).Nonempty)
    {K : I -> Type v} [forall i, Fintype (K i)]
    (z : (i : I) -> K i) (d : I -> Nat) (e : J -> I -> Nat) (b : OrderGap S -> Real)
    {x : S -> Real} {f : RingHom (Classes.{u, v, w} S F) NNReal}

/-- A row of log costs including the charge and subtracting the target.
A constant charge is represented by a constant vector. -/
def orderLoss (K : I -> Type v) [forall i, Fintype (K i)] (j : J) (k : OrderGap S) : Real :=
  gapRow R ne K (e j) k + b k - gapRow R ne K d k

/-- Log target less charges and log cost of the complete sum at one point. -/
def orderMargin (x : S -> Real) (f : RingHom (Classes.{u, v, w} S F) NNReal) : Real :=
  Real.log (f (networkRow F (fun i t => Membership.mem (R i) t) z d) : Real) -
    (Finset.univ.sum fun k => gapMass x k * b k) -
    Real.log (f (Finset.univ.sum fun j =>
      networkRow F (fun i t => Membership.mem (R i) t) z (e j)) : Real)

variable [Nonempty J]

/-- Exact reduction of the signed margin, factoring the common target
and charge out of the exponential sum only once. -/
theorem orderMargin_eq (h : Attains x f) (hx : Monotone x) :
    orderMargin R z d e b x f = margin (orderLoss R ne d e b K) (gapMass x) := by
  let c := (Finset.univ.sum fun k => gapMass x k * b k) -
    Finset.univ.sum fun k => gapMass x k * gapRow R ne K d k
  let r j := Finset.univ.sum fun k => gapMass x k * gapRow R ne K (e j) k
  have mix (j : J) : rowMix (orderLoss R ne d e b K) (gapMass x) j = r j + c := by
    simp only [rowMix, orderLoss, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, r, c]
    ring
  have eq : expBill (orderLoss R ne d e b K) (gapMass x) =
      (Finset.univ.sum fun j => Real.exp (r j)) * Real.exp c := by
    simp only [expBill, mix, Real.exp_add, Finset.sum_mul]
  have pos : 0 < Finset.univ.sum fun j => Real.exp (r j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [orderMargin, h.log_row R ne hx z d, h.eval_sum R ne hx z Finset.univ e,
    margin, eq, Real.log_mul pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  unfold c r
  ring

variable [Nontrivial S]

/-- The dual uses the worst consecutive gap in this order. -/
def orderDual (K : I -> Type v) [forall i, Fintype (K i)] (p : J -> Real) : Real :=
  let : Nonempty (OrderGap S) := Nonempty.intro (Subtype.mk Top.top bot_lt_top)
  dualPrice (orderLoss R ne d e b K) p

/-- A certificate on the row indices applies simultaneously to every
monotone placement of span one and every span-attaining point there. -/
theorem order_upper (hx : NetworkWeights (gapMass x)) (h : Attains x f)
    {p : J -> Real} (hp : NetworkWeights p) :
    orderMargin R z d e b x f <= orderDual R ne d e b K p := by
  let : Nonempty (OrderGap S) := Nonempty.intro (Subtype.mk Top.top bot_lt_top)
  rw [orderMargin_eq R ne z d e b h ((gapMass_iff x).mp hx).1]
  exact weak_duality _ hx hp

/-- The best placement has a matching upper certificate. The point may
depend on the placement and works for all reader sets at that placement. -/
theorem order_optimum (F : Type w) [Field F] :
    Exists fun x : S -> Real => And (NetworkWeights (gapMass x))
      (Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal => And (Attains x f)
        (Exists fun p => And (NetworkWeights p)
          (orderMargin R z d e b x f = orderDual R ne d e b K p))) := by
  let : Nonempty (OrderGap S) := Nonempty.intro (Subtype.mk Top.top bot_lt_top)
  have m := price_duality (orderLoss R ne d e b K)
  have h : NetworkWeights (gapMass (gapPoint m.choose)) := by
    rw [gapMass_gapPoint]
    exact m.choose_spec.1
  have pt := exists_order_point.{u, v, w} F h
  have cert := m.choose_spec.2
  refine Exists.intro _ (And.intro h (Exists.intro _ (And.intro pt.choose_spec
    (Exists.intro _ (And.intro cert.choose_spec.1 ?_)))))
  rw [orderMargin_eq R ne z d e b pt.choose_spec (gapPoint_mono m.choose_spec.1.1),
    gapMass_gapPoint]
  exact cert.choose_spec.2

/-- All margins are at most the threshold exactly when a single row
distribution can certify it. Use zero to reject a strict gain. -/
theorem order_reject_iff (F : Type w) [Field F] (t : Real) :
    (forall x, NetworkWeights (gapMass x) ->
      forall f : RingHom (Classes.{u, v, w} S F) NNReal, Attains x f ->
        orderMargin R z d e b x f <= t) <->
      Exists fun p => And (NetworkWeights p) (orderDual R ne d e b K p <= t) := by
  constructor
  next =>
    intro h
    have a := order_optimum R ne z d e b F
    have q := a.choose_spec.2
    have cert := q.choose_spec.2
    refine Exists.intro _ (And.intro cert.choose_spec.1 ?_)
    rw [<- cert.choose_spec.2]
    exact h _ a.choose_spec.1 _ q.choose_spec.1
  next =>
    intro cert x hx g hg
    exact (order_upper R ne z d e b hx hg cert.choose_spec.1).trans cert.choose_spec.2

/-- A strict gain over any prescribed threshold is possible exactly when
every row distribution gives an upper certificate above that threshold. -/
theorem order_gain_iff (F : Type w) [Field F] (t : Real) :
    (Exists fun x : S -> Real => And (NetworkWeights (gapMass x))
      (Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal => And (Attains x f)
        (t < orderMargin R z d e b x f))) <->
      forall p, NetworkWeights p -> t < orderDual R ne d e b K p := by
  constructor
  next =>
    intro a p hp
    have q := a.choose_spec.2
    exact q.choose_spec.2.trans_le (order_upper R ne z d e b a.choose_spec.1 q.choose_spec.1 hp)
  next =>
    intro h
    have a := order_optimum R ne z d e b F
    have q := a.choose_spec.2
    have cert := q.choose_spec.2
    refine Exists.intro _ (And.intro a.choose_spec.1
      (Exists.intro _ (And.intro q.choose_spec.1 ?_)))
    rw [cert.choose_spec.2]
    exact h _ cert.choose_spec.1

/-- To test a given placement against every other placement in the
order, check its own shares once in each gap. -/
theorem order_optimal_iff (hx : NetworkWeights (gapMass x)) (h : Attains x f) :
    (forall y, NetworkWeights (gapMass y) ->
      forall g : RingHom (Classes.{u, v, w} S F) NNReal, Attains y g ->
        orderMargin R z d e b y g <= orderMargin R z d e b x f) <->
      forall k, penalty (orderLoss R ne d e b K)
        (rowShare (orderLoss R ne d e b K) (gapMass x)) k <= orderMargin R z d e b x f := by
  let : Nonempty (OrderGap S) := Nonempty.intro (Subtype.mk Top.top bot_lt_top)
  rw [orderMargin_eq R ne z d e b h ((gapMass_iff x).mp hx).1,
    <- margin_optimal_iff _ hx]
  constructor
  next =>
    intro all a ha
    have hy : NetworkWeights (gapMass (gapPoint a)) := by rwa [gapMass_gapPoint]
    have g := exists_order_point.{u, v, w} F hy
    have r := all _ hy _ g.choose_spec
    rwa [orderMargin_eq R ne z d e b g.choose_spec (gapPoint_mono ha.1), gapMass_gapPoint] at r
  next =>
    intro all y hy g hg
    rw [orderMargin_eq R ne z d e b hg ((gapMass_iff y).mp hy).1]
    exact all _ hy

variable {P : Type*} [Nonempty P]
    (g : P -> RingHom (Classes.{u, v, w} S F) NNReal)
    (hm : forall i, Monotone (g i))
    (sp : forall i j, labelPrice (g i) 1 (fun t => Membership.mem (R j) t) =
      (R j).sup' (ne j) x - (R j).inf' (ne j) x)

include hm sp in
omit [Nontrivial S] [Nonempty J] [Nonempty P] in
/-- The whole family has the same cost on the given direct sum. It
suffices to prescribe prices on the labels used here. No domination
of the points by a Gaussian rank bound is required. -/
theorem order_family_value (hx : Monotone x) (i : P) :
    (g i (Finset.univ.sum fun j =>
        networkRow F (fun l t => Membership.mem (R l) t) z (e j)) : Real) =
      Finset.univ.sum fun j => Real.exp
        (Finset.univ.sum fun k => gapMass x k * gapRow R ne K (e j) k) := by
  rw [networkQuote_eval _ (hm i) (R := fun l t => Membership.mem (R l) t) (fun l => ne l)]
  rw [show (fun j => labelPrice (g i) 1 (fun t => Membership.mem (R j) t)) =
    (fun j => (R j).sup' (ne j) x - (R j).inf' (ne j) x) from funext (sp i)]
  exact quote_spans R ne K hx Finset.univ e

/-- Evaluate a cost in multiplicative units relative to the target.
This convention gives a zero approximation cost zero. -/
def costRatio (x : S -> Real) (f : RingHom (Classes.{u, v, w} S F) NNReal)
    (A : Classes.{u, v, w} S F) : Real :=
  (f A : Real) * Real.exp (Finset.univ.sum fun k => gapMass x k * b k) /
    (f (networkRow F (fun i t => Membership.mem (R i) t) z d) : Real)

include hm sp in
omit [Nontrivial S] [Nonempty J] in
/-- The supremum of the charged relative cost over an arbitrary nonempty
family of points agreeing on the used labels equals the exponential
bill. This assertion is in multiplicative units. -/
theorem order_family_exact (hx : Monotone x) :
    let A := Finset.univ.sum fun j => networkRow F (fun i t => Membership.mem (R i) t) z (e j)
    iSup (fun i => costRatio R z d b x (g i) A) =
      expBill (orderLoss R ne d e b K) (gapMass x) := by
  intro A
  have each (i : P) : costRatio R z d b x (g i) A =
      expBill (orderLoss R ne d e b K) (gapMass x) := by
    have v := order_family_value R ne z (fun _ : Unit => d) g hm sp hx i
    simp only [Fintype.sum_unique] at v
    unfold costRatio A
    rw [order_family_value R ne z e g hm sp hx i, v, Finset.sum_mul, Finset.sum_div, expBill]
    apply Finset.sum_congr rfl
    intro j _
    rw [<- Real.exp_add, <- Real.exp_sub]
    simp only [rowMix, orderLoss, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  simp only [each, ciSup_const]

include hm sp in
omit [Nontrivial S] [Nonempty J] in
/-- A restriction of the direct sum inherits the uniform upper bound.
The family need not agree on the restricted tensor itself. -/
theorem order_family_upper (hx : Monotone x) (A : Classes.{u, v, w} S F)
    (res : A <= Finset.univ.sum fun j =>
      networkRow F (fun i t => Membership.mem (R i) t) z (e j)) :
    iSup (fun i => costRatio R z d b x (g i) A) <=
      expBill (orderLoss R ne d e b K) (gapMass x) := by
  apply ciSup_le
  intro i
  have s := order_family_exact R ne z d e b (fun _ : Unit => g i)
    (fun _ => hm i) (fun _ => sp i) hx
  simp only [ciSup_const] at s
  rw [<- s]
  unfold costRatio
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hm i res)) (Real.exp_pos _).le)
    (NNReal.coe_nonneg _)

end TensorGeometry.WeightedCut

end
