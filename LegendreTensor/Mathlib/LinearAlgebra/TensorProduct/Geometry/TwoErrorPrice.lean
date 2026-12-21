/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ChargeDuality

/-!
# The two-error price test

Group zero pays its full log approximation ratio. Groups one and two
pay only positive log excesses. All logarithms, including entropy,
are natural. The three matrices have separate row types and a common
finite set of gaps. A zero error can use a single zero loss row.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.WeightedCut

universe u v w

open Classes

variable {K : Type*} [Fintype K] {J : Fin 3 -> Type*}
    [forall i, Fintype (J i)] (L : (i : Fin 3) -> J i -> K -> Real)
    (c : Fin 3 -> Real)

/-- Entropy charge with the convention that a zero weight costs zero. -/
def errorEntropy : Real := -(Finset.univ.sum fun i => c i * Real.log (c i))

/-- The lower multiplier bounds fix only the approximation term. -/
def mandatory (i : Fin 3) : Real := if i = 0 then c i else 0

/-- The signed margin after the two separate error charges and entropy. -/
def errorMargin (a : K -> Real) : Real :=
  -(c 0 * Real.log (expBill (L 0) a) +
    c 1 * max 0 (Real.log (expBill (L 1) a)) +
    c 2 * max 0 (Real.log (expBill (L 2) a))) - errorEntropy c

/-- A zero excess can be encoded even when a nonempty list is required. -/
theorem unit_error (a : K -> Real) :
    max 0 (Real.log (expBill (fun (_ : Unit) (_ : K) => 0) a)) = 0 := by
  simp [expBill, rowMix]

/-- The mandatory term is fixed and the other two weights range
independently between zero and the corresponding budget. -/
theorem mandatory_bounds (hc : 0 <= c) : And (0 <= mandatory c) (mandatory c <= c) := by
  constructor
  next => intro i; unfold mandatory; split <;> first | exact le_rfl | exact hc i
  next => intro i; unfold mandatory; split <;> first | exact le_rfl | exact hc i

/-- The three explicit terms agree with the joint clipped cost. -/
theorem errorMargin_eq (hc : 0 <= c) (a : K -> Real) :
    errorMargin L c a = -clipped L (mandatory c) c a - errorEntropy c := by
  simp only [errorMargin, clipped, Fin.sum_univ_three, mandatory]
  simp [mul_max_of_nonneg _ _ (hc 1), mul_max_of_nonneg _ _ (hc 2)]

variable [Nonempty K] [forall i, Nonempty (J i)]

/-- A proposed dual certificate bounds the entire three-term comparison. -/
theorem two_error_upper (hc : 0 <= c) {a : K -> Real} (ha : NetworkWeights a)
    {t : Fin 3 -> Real} {p : (i : Fin 3) -> J i -> Real}
    (w : ChargeWitness (mandatory c) c t p) :
    errorMargin L c a <= chargeCap L t p - errorEntropy c := by
  rw [errorMargin_eq L c hc]
  exact sub_le_sub (charge_weak L (mandatory_bounds c hc).1 ha w) le_rfl

/-- A single placement and one compatible multiplier vector attain the
optimum. Both errors can have ties at that placement. -/
theorem two_error_optimum (hc : 0 <= c) :
    Exists fun a => And (NetworkWeights a) (Exists fun t =>
      And (ActiveCharge L (mandatory c) c a t)
        (errorMargin L c a = chargeCap L t (groupShares L a) - errorEntropy c)) := by
  have h := mandatory_bounds c hc
  have m := charge_duality L h.1 h.2
  have v := m.choose_spec.2
  refine Exists.intro _ (And.intro m.choose_spec.1
    (Exists.intro _ (And.intro v.choose_spec.1 ?_)))
  rw [errorMargin_eq L c hc]
  exact congrArg (fun y => y - errorEntropy c) v.choose_spec.2

/-- No placement has positive margin precisely when one legal dual
certificate is at or below the entropy threshold. -/
theorem two_error_reject_iff (hc : 0 <= c) :
    (forall a, NetworkWeights a -> errorMargin L c a <= 0) <->
      Exists fun t => Exists fun p => And (ChargeWitness (mandatory c) c t p)
        (chargeCap L t p <= errorEntropy c) := by
  have h := mandatory_bounds c hc
  simp only [errorMargin_eq L c hc, sub_nonpos]
  exact charge_reject_iff L h.1 h.2 _

/-- Exact positive comparison, quantified over the entire closed
placement simplex and all legal error certificates. -/
theorem two_error_gain_iff (hc : 0 <= c) :
    (Exists fun a => And (NetworkWeights a) (0 < errorMargin L c a)) <->
      forall t p, ChargeWitness (mandatory c) c t p -> errorEntropy c < chargeCap L t p := by
  constructor
  next =>
    intro m t p w
    exact sub_pos.mp (m.choose_spec.2.trans_le (two_error_upper L c hc m.choose_spec.1 w))
  next =>
    intro h
    have m := two_error_optimum L c hc
    have v := m.choose_spec.2
    refine Exists.intro _ (And.intro m.choose_spec.1 ?_)
    rw [v.choose_spec.2]
    exact sub_pos.mpr (h _ _ (And.intro v.choose_spec.1.1
      (fun i => rowShare_weights (L i) m.choose)))

/-- The criterion for an individual placement retains a single vector
at all tied errors and uses the actual normalized row contributions. -/
theorem two_error_optimal_iff (hc : 0 <= c) {a : K -> Real} (ha : NetworkWeights a) :
    (forall b, NetworkWeights b -> errorMargin L c b <= errorMargin L c a) <->
      Exists fun t => And (ActiveCharge L (mandatory c) c a t)
        (forall k, chargeColumn L t (groupShares L a) k - errorEntropy c <=
          errorMargin L c a) := by
  have h := mandatory_bounds c hc
  simp only [errorMargin_eq L c hc, sub_le_sub_iff_right, neg_le_neg_iff]
  exact clipped_optimal_iff L h.1 h.2 ha

end TensorGeometry.WeightedCut

end
