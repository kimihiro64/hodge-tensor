/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.BoundarySlots
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CurvePrice

/-!
# Weight for joint evaluation on commutative domains

Use the full alphabet at each frequency, charging the actual common
multiplication boundary on the selected register spaces.
-/

set_option autoImplicit false

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open Matrix.Joint TensorGeometry.Classes

variable {t : Nat} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Allow mixed evaluation spaces and even discarded copies. -/
def boundaryPrice (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t)) : Prop :=
  forall (J : Type) [Fintype J] (d : J -> Nat) (S : ZMod (2^t) -> Selection J)
    (R : J -> Type) [forall j, CommRing (R j)] [forall j, IsDomain (R j)]
    [forall j, Algebra Complex (R j)] (P : (j : J) -> Letter t K -> R j)
    (V : (j : J) -> Submodule Complex (R j)) [forall j, FiniteDimensional Complex (V j)]
    (m r : Nat), 0 < m -> t^10 * r <= m ->
    boundaryCover R P V (fun z => fun i : Letter t K => response A (Fintype.card K) i z) S d m r ->
    let M := Fintype.card K ^ 2 * t
    let s := tupleMass d (compatible a d m S)
    2^M <= s /\ 2^(27*M) * 2^M <= s^28

theorem boundary_price (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (dist : Function.Injective (fun z => fun i : Letter t K => response A (Fintype.card K) i z))
    (ht : 8 <= t) (size : Fintype.card K <= 16*t) : boundaryPrice a A := by
  intro J inst d S R cr dom alg P V fv m r hm hr cover
  let B := ZMod (8 * Fintype.card K + 1)
  let f := fun i : Letter t K => fun b : B => ZMod.stdAddChar b ^ i.2.val
  let N := Fintype.card (Prod (Letter t K) B)
  have eq : N = 8*t*(8*Fintype.card K+1)*(8*Fintype.card K+1) := by
    simp [N, Letter, B]
  have pos : 0 < N := by
    rw [eq]
    have : 0 < t := by omega
    positivity
  have small : 8*N + 1 < t^10 := by
    have tp : 0 < t := by omega
    have big : 1065026 <= t^7 :=
      le_trans (by decide : 1065026 <= 8^7) (Nat.pow_le_pow_left ht _)
    have cnt : 8*Fintype.card K+1 <= 129*t := by omega
    have cap : N <= 8*t*(129*t)*(129*t) := by
      rw [eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ cnt) cnt
    have cube : 0 < t^3 := by positivity
    have budget : 1065026*t^3 <= t^10 := by
      rw [show 10 = 7+3 by decide, pow_add]
      exact Nat.mul_le_mul_right _ big
    linarith only [cap, cube, budget]
  have paid : (8*N+1)*r < m := by
    rcases Nat.eq_zero_or_pos r with e | p
    next => simpa [e] using hm
    next => exact (Nat.mul_lt_mul_of_pos_right small p).trans_le hr
  have slots := boundary_slots R P V
    (fun z => fun i : Letter t K => response A (Fintype.card K) i z)
    dist f (fun z i => Exists.intro (symbol (Fintype.card K) (A i.1) z) rfl)
    S d pos paid cover
  refine Exists.elim slots fun g hg => ?_
  have bound := retained_card a S id g hg.1 hg.2 (fun z => Exists.intro (g z) (hg.2 z))
  rw [ZMod.card, <- pow_mul, Nat.mul_comm t] at bound
  intro M s
  refine And.intro bound ?_
  rw [<- pow_add, show 27*M+M = M*28 by ring, pow_mul]
  exact Nat.pow_le_pow_left bound _

end
end FiniteChannel.Dyadic.Plane
