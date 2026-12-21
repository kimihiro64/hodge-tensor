/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.SignedTensor
import SignedSlot

/-!
# Signed tensor powers of a failed cycle test

The complementary space is arbitrary. The two operators are zero
there and the sign acts as the identity. The tensor identities
are unconditional. The rank estimate applies to any compatible
embedded space satisfying the indicated pairing conditions.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open PiTensorProduct TensorInsertion Module

namespace LegendreTensor.Hodge
noncomputable section

variable {V : Type} [AddCommGroup V] [Module Rat V]
    (H C : Submodule Rat V)

/-- Total signed operators and the remaining rank test for one choice
of complementary space and number of factors. -/
def powerTest (u : Module.Dual Rat H) (h : H)
    (U : Type) [AddCommGroup U] [Module Rat U] (n : Nat) : Prop :=
  let S := (slotSign H).prodMap (1 : Module.End Rat U)
  let d := (slotInsert H u).prodMap (0 : Module.End Rat U)
  let q := (slotRemove H h).prodMap (0 : Module.End Rat U)
  let P := d * q + q * d
  let D := (Finset.univ : Finset (Fin n)).sum (signedMap S d)
  let Q := (Finset.univ : Finset (Fin n)).sum (signedMap S q)
  D * D = 0 /\ Q * Q = 0 /\
  D * Q + Q * D = (Finset.univ : Finset (Fin n)).sum (singleMap P) /\
  (forall z : Prod (CycleSlot H) U, P z = ((z.1.1, HSMul.hSMul (z.1.2 h) u), 0)) /\
  forall (W : Type) [AddCommGroup W] [Module Rat W] [Module.Finite Rat W]
    (A : Submodule Rat W) (pair : LinearMap (RingHom.id Rat) W (Module.Dual Rat W)),
    Function.Injective pair ->
    forall (F G : Fin n -> Module.End Rat W)
      (e : LinearMap (RingHom.id Rat) W
        (PiTensorProduct Rat (fun _ : Fin n => Prod (CycleSlot H) U))),
    Function.Injective e ->
    (forall i x, e (F i x) = signedMap S d i (e x)) ->
    (forall i x, e (G i x) = signedMap S q i (e x)) ->
    (forall i (a b : A), pair (F i a) b = 0) ->
    ((forall i (a : A), Membership.mem A (F i a)) \/
      (forall i (a b : A), pair (G i a) b = 0)) ->
    2 * pairingRank A pair <= finrank Rat W +
      finrank Rat (LinearMap.range ((patternMap P Bot.bot).comp e))

/-- The same normalized pair works for every complement and every length. -/
def powerWitness (T : Submodule Rat H) : Prop :=
  Exists fun u : Module.Dual Rat H =>
  Exists fun h : H =>
    u h = 1 /\ visibleClasses H C <= LinearMap.ker u /\
    (T <= LinearMap.ker u \/ (forall x : T.dualAnnihilator, x.val h = 0)) /\
    forall (U : Type) [AddCommGroup U] [Module Rat U] (n : Nat), powerTest H u h U n

/-- No representation of a dual vector by a geometric class is needed
for the action on formal tensor powers. -/
theorem powerWitness_of_slot (T : Submodule Rat H) (slot : signedSlot H C T) :
    powerWitness H C T := by
  refine Exists.elim slot (fun u hu => ?_)
  refine Exists.elim hu (fun h hh => ?_)
  have silent (R : Submodule Rat H)
      (kill : forall z, Membership.mem (slotSilent H R) (slotInsert H u z)) :
      R <= LinearMap.ker u := by
    intro x hx
    have eq : HSMul.hSMul (1 : Rat) (u x) = 0 :=
      (Submodule.mem_dualAnnihilator _).mp (kill (1, 0)) x hx
    exact LinearMap.mem_ker.mpr ((one_smul Rat (u x)).symm.trans eq)
  refine Exists.intro u (Exists.intro h
    (And.intro hh.1 (And.intro (silent _ hh.2.1) (And.intro ?_ ?_))))
  next =>
    cases hh.2.2.1 with
    | inl stable => exact Or.inl (silent T stable)
    | inr kill =>
      right
      intro x
      exact congrArg Prod.fst (kill (Subtype.mk (0, x.val) x.property))
  next =>
    intro U _ _ n
    let S := (slotSign H).prodMap (1 : Module.End Rat U)
    let d := (slotInsert H u).prodMap (0 : Module.End Rat U)
    let q := (slotRemove H h).prodMap (0 : Module.End Rat U)
    have rules := hh.2.2.2
    have ss : S * S = 1 := by
      unfold S
      rw [LinearMap.prodMap_mul, rules.2.2.1, one_mul, LinearMap.prodMap_one]
    have dd : d * d = 0 := by
      unfold d
      rw [LinearMap.prodMap_mul, rules.1, zero_mul, LinearMap.prodMap_zero]
    have qq : q * q = 0 := by
      unfold q
      rw [LinearMap.prodMap_mul, rules.2.1, zero_mul, LinearMap.prodMap_zero]
    have anti (a : Module.End Rat (CycleSlot H))
        (ha : slotSign H * a = -(a * slotSign H)) :
        S * a.prodMap (0 : Module.End Rat U) = -(a.prodMap (0 : Module.End Rat U) * S) := by
      unfold S
      rw [LinearMap.prodMap_mul, LinearMap.prodMap_mul, ha, one_mul, mul_one]
      apply LinearMap.ext
      intro z
      simp
    have sd : S * d = -(d * S) := anti _ rules.2.2.2.1
    have sq : S * q = -(q * S) := anti _ rules.2.2.2.2.1
    have proj (z : Prod (CycleSlot H) U) :
        (d * q + q * d) z = ((z.1.1, HSMul.hSMul (z.1.2 h) u), 0) := by
      unfold d q
      rw [LinearMap.prodMap_mul, LinearMap.prodMap_mul, <- LinearMap.prodMap_add,
        zero_mul, zero_add, LinearMap.prodMap_apply, rules.2.2.2.2.2]
      rfl
    have pp : (d * q + q * d) * (d * q + q * d) = d * q + q * d := by
      apply LinearMap.ext
      intro z
      rw [Module.End.mul_apply, proj, proj]
      simp [hh.1]
    refine And.intro (sum_square_zero _ (signedMap_square S d dd)
      (signedMap_anti S d d sd sd)) (And.intro (sum_square_zero _ (signedMap_square S q qq)
      (signedMap_anti S q q sq sq)) (And.intro ?_ (And.intro proj ?_)))
    next =>
      rw [sum_anticommutator _ _ (signedMap_anti S d q sd sq)]
      exact Finset.sum_congr rfl (fun i _ => signedMap_pair S d q ss i)
    next =>
      intro W _ _ _ A pair sep
      exact signedMap_bound A pair sep S d q ss dd qq sd sq pp

/-- Failure selects one variety and one degree. They work for every
test subspace, complement and tensor length, in this order. -/
theorem not_hodge_forces_powers (failure : Not HodgeConjecture) :
    Exists fun X : CycleBase =>
    Exists fun integral : IsIntegral X.left =>
    Exists fun smooth : Smooth X.hom =>
    Exists fun projective : IsProjective X.hom =>
    Exists fun p : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      let L := hodgeClasses Rat X p
      let A := sSup {Submodule.span Rat {cycleComponentSheafClass X x hx} |
        (x : X.left) (hx : Order.coheight x = p)}
      forall T : Submodule Rat L, powerWitness L A T := by
  have bad := mt hodge_iff_no_signedSlot.mpr failure
  refine Exists.elim (not_forall.mp bad) (fun X hX => ?_)
  refine Exists.elim (not_forall.mp hX) (fun integral hi => ?_)
  refine Exists.elim (not_forall.mp hi) (fun smooth hs => ?_)
  refine Exists.elim (not_forall.mp hs) (fun projective hp => ?_)
  refine Exists.elim (not_forall.mp hp) (fun p h => ?_)
  refine Exists.intro X (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro p ?_))))
  intro L A T
  apply powerWitness_of_slot L A T
  by_contra no
  apply h
  intro R
  exact (cycle_iff_no_signedSlot L A R).mp ((cycle_iff_no_signedSlot L A T).mpr no)

end
end LegendreTensor.Hodge
