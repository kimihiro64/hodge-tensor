/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.CliffordRecovery
import SupportTransfer

/-!
# Rank tests inspired by the withdrawn K3 construction

The cap equations, a geometric object giving the stated periods,
and the dimension budget are explicit hypotheses. No existence result
for the object or identification of a geometric obstruction is assumed
by the library's statement of the rational Hodge conjecture.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open Module

namespace LegendreTensor.Hodge
noncomputable section

variable {K H E P : Type*} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup E] [Module K E] [AddCommGroup P] [Module K P]
    [Module.Finite K H] [Module.Finite K E]

/-- Data on the measured part of a candidate. The four coordinates
record the three auxiliary components and the middle K3 coordinate.
The scalar coordinate of the lowering operator is read separately. -/
structure CapReadings {R N : Type*} [Ring R] [Algebra K R]
    [AddCommGroup N] [Module K N] (ev : LinearMap (RingHom.id K) H E)
    (tr : LinearMap (RingHom.id K) E P) (G : LinearMap (RingHom.id K) N R)
    (B : Fin 2 -> R) (U : R) where
  mark : LinearMap (RingHom.id K) H (Fin 4 -> K)
  lower : LinearMap (RingHom.id K) H R
  scalar : Dual K R
  unit : scalar 1 = 1
  coefficient : H -> Dual K N
  square : forall a y, lower a * (G y * G y) = (G y * G y) * lower a
  relative : forall a, tr (ev a) = 0 -> mark a = 0 ->
    forall i, lower a * B i = B i * lower a
  separate : forall a, tr (ev a) = 0 -> mark a = 0 -> lower a = 0 -> a = 0
  equation : forall a, tr (ev a) = 0 -> mark a = 0 ->
    forall y, lower a * G y - G y * lower a = HSMul.hSMul (coefficient a y) U

variable {R N : Type*} [Ring R] [Algebra K R] [AddCommGroup N] [Module K N]
    (ev : LinearMap (RingHom.id K) H E) (tr : LinearMap (RingHom.id K) E P)
    (G : LinearMap (RingHom.id K) N R) (B : Fin 2 -> R) (D J U : R)

/-- The chirality direction is forced by six independent cap-kernel
directions. A dimension allowance of thirteen above the nominal bound
still suffices for this step. -/
theorem cap_direction
    (inv : D * J = 1) (anti : forall y, J * G y + G y * J = 0)
    (auxJ : forall i, J * B i = B i * J) (auxG : forall y i, G y * B i = B i * G y)
    (joint : forall Z : R, (forall y, Z * G y = G y * Z) ->
      (forall i, Z * B i = B i * Z) ->
      Exists fun c : K => Z = HSMul.hSMul c (1 : R))
    (data : CapReadings ev tr G B U)
    (d : Nat) (small : d <= 13) (budget : finrank K E + 19 <= finrank K H + d) :
    Exists fun c : K => Not (c = 0) /\ U = HSMul.hSMul c D := by
  let cap := tr.comp ev
  have le : finrank K (LinearMap.range cap) <= finrank K E :=
    le_trans (Submodule.finrank_mono (LinearMap.range_comp_le_range ev tr))
      (LinearMap.finrank_range_le tr)
  have gap : finrank K (LinearMap.range cap) + (finrank K (Fin 4 -> K) + 1) < finrank K H := by
    rw [finrank_pi, Fintype.card_fin]
    omega
  refine Exists.elim (LinearMap.exists_commutator_of_rank_gap G B joint cap data.mark
    data.lower data.scalar data.unit data.relative data.separate gap) (fun a ha => ?_)
  refine Exists.elim ha.2.2 (fun t ht => ?_)
  exact LinearMap.line_commutator_rigidity G B D J inv anti auxJ joint
    (data.coefficient a) (data.lower a) U (data.square a) (data.relative a ha.1 ha.2.1)
    auxG (data.equation a ha.1 ha.2.1) t ht

/-- A cap kernel of dimension at most nineteen and the exact middle
space bound imply injectivity. With slack the kernel may survive. -/
theorem cap_trace_bound (d : Nat) (cap : finrank K (LinearMap.ker (tr.comp ev)) <= 19)
    (budget : finrank K E + 19 <= finrank K H + d) :
    finrank K (LinearMap.ker tr) <= d /\ (d = 0 -> Function.Injective tr) := by
  have bound := LinearMap.trace_kernel_le_of_composite ev tr 19 d cap budget
  refine And.intro bound ?_
  intro hz
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  omega

omit [Module.Finite K E] in
/-- An obstruction in the image of evaluation dies if its trace
vanishes and the rank of evaluation meets the sharper bound. -/
theorem cap_obstruction_zero (cap : finrank K (LinearMap.ker (tr.comp ev)) <= 19)
    (budget : finrank K (LinearMap.range ev) + 19 <= finrank K H)
    (o : E) (mem : Membership.mem (LinearMap.range ev) o) (zero : tr o = 0) : o = 0 :=
  LinearMap.trace_zero_of_mem_range ev tr 19 cap budget o mem zero

/-- Even at the specified dimension of nineteen, one extra dimension
can invalidate full trace injectivity in the linear system. -/
theorem cap_trace_defect_one (F : Type*) [Field F] :
    Exists fun evaluate : LinearMap (RingHom.id F) (Prod F (Fin 19 -> F)) (Prod F F) =>
    Exists fun trace : LinearMap (RingHom.id F) (Prod F F) F =>
      finrank F (LinearMap.ker (trace.comp evaluate)) = 19 /\
      finrank F (Prod F F) + 19 = finrank F (Prod F (Fin 19 -> F)) + 1 /\
      finrank F (LinearMap.range evaluate) + 19 <= finrank F (Prod F (Fin 19 -> F)) /\
      Not (Function.Injective trace) :=
  LinearMap.trace_defect_one F 19

variable [Algebra Rat K] (X : CycleBase) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (p : Nat)

set_option maxHeartbeats 850000 in
/-- One cycle with the measured periods suffices. No rationality
or sign is required for the proportionality scalar. -/
theorem algebraic_of_cap_readings
    (inv : D * J = 1) (anti : forall y, J * G y + G y * J = 0)
    (auxJ : forall i, J * B i = B i * J) (auxG : forall y i, G y * B i = B i * G y)
    (joint : forall Z : R, (forall y, Z * G y = G y * Z) ->
      (forall i, Z * B i = B i * Z) ->
      Exists fun c : K => Z = HSMul.hSMul c (1 : R))
    (data : CapReadings ev tr G B U)
    (d : Nat) (small : d <= 13) (budget : finrank K E + 19 <= finrank K H + d)
    (v : AmbientClass X (2*p)) (z : CycleSum X p)
    (read : PeriodDomain X p -> Dual K R)
    (target : forall b, read b D = algebraMap Rat K (rationalPeriod X p v b))
    (observed : forall b, read b U = algebraMap Rat K (sumPeriod X p z b)) :
    Membership.mem (algebraicCycleClassSpan X p) v := by
  refine Exists.elim (cap_direction ev tr G B D J U inv anti auxJ auxG joint data
    d small budget) (fun c hc => ?_)
  apply (algebraic_iff_lift_tests X p v).mpr
  intro b lift
  have zero : sumPeriod X p z b = 0 := by
    rw [sumPeriod_apply]
    apply Finset.sum_eq_zero
    intro i _
    have h := (componentPeriod_zero_iff X p (z.point i) (z.codim i) b).mpr
      (lift (z.point i) (z.codim i))
    rw [h, mul_zero]
  have h := observed b
  rw [zero, map_zero, hc.2, map_smul, target, smul_eq_mul] at h
  exact (map_eq_zero_iff _ (algebraMap Rat K).injective).mp
    ((mul_eq_zero.mp h).resolve_left hc.1)

end
end LegendreTensor.Hodge
