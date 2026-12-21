/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FrameCosts
import LegendreTensor.Mathlib.LinearAlgebra.LatticeRetraction

/-!
# Integral period tests and simultaneous cycle congruences

The integer lattice is the span of a specified rational homology basis.
There is no comparison with a topological integral lattice in this definition.
The cycle span retains its original rational coefficients.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- Use a single ambient homology lattice, fixed independently of the prime. -/
def periodLattice (B : Module.Basis I Rat (PeriodDomain X p)) : Submodule Int (PeriodDomain X p) := Submodule.span Int (Set.range B)

def integralPeriods (v : AmbientClass X (2*p)) : Prop :=
  forall x, Membership.mem (periodLattice X p B) x ->
    Exists fun z : Int => rationalPeriod X p v x = z

def periodCongruent (q : Nat) (v w : AmbientClass X (2*p)) : Prop :=
  forall x, Membership.mem (periodLattice X p B) x ->
    Exists fun z : Int => rationalPeriod X p v x - rationalPeriod X p w x = (q:Rat) * z

def divisibleObservers (q : Nat) (v : AmbientClass X (2*p)) : Prop :=
  forall x, Membership.mem (periodLattice X p B) x -> liftsEverywhere X p x ->
    Exists fun z : Int => rationalPeriod X p v x = (q:Rat) * z

set_option maxHeartbeats 1200000 in
/-- Clearing the finitely many basis periods suffices for the entire
integer lattice. The scale is chosen before the prime or the support. -/
theorem clear_periods [Fintype I] (v : AmbientClass X (2*p)) :
    Exists fun D : Nat => 0 < D /\ integralPeriods X p B (HSMul.hSMul (D:Rat) v) := by
  let L := rationalPeriod X p
  let d (i : I) := (L v (B i)).den
  let D := Finset.univ.prod d
  refine Exists.intro D (And.intro (Finset.prod_pos (fun _ _ => Rat.den_pos _)) ?_)
  let F := L (HSMul.hSMul (D:Rat) v)
  intro x hx
  change Exists fun z : Int => F x = z
  change Membership.mem (Submodule.span Int (Set.range B)) x at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    refine Exists.elim hy (fun i hi => ?_)
    rw [<- hi]
    let t := L v (B i)
    have dvd : Dvd.dvd t.den D := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    refine Exists.elim dvd (fun k hk => ?_)
    refine Exists.intro (t.num * (k:Int)) ?_
    unfold F
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    change (D:Rat) * t = _
    rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]
  | zero => exact Exists.intro 0 ((map_zero F).trans Int.cast_zero.symm)
  | add x y _ _ hx hy =>
    refine Exists.elim hx (fun a ha => Exists.elim hy (fun b hb => ?_))
    refine Exists.intro (a+b) ?_
    rw [map_add, ha, hb, Int.cast_add]
  | smul a y _ h =>
    refine Exists.elim h (fun b hb => ?_)
    refine Exists.intro (a*b) ?_
    rw [<- Int.cast_smul_eq_zsmul Rat, map_smul, smul_eq_mul, hb, Int.cast_mul]

/-- The subspace of observers surviving all component exclusions. -/
def persistentSubspace : Submodule Rat (PeriodDomain X p) where
  carrier := {x | liftsEverywhere X p x}
  zero_mem' := fun _ _ => Exists.intro 0 (map_zero _)
  add_mem' := by
    intro x y hx hy t ht
    apply (componentPeriod_zero_iff X p t ht _).mp
    rw [map_add, (componentPeriod_zero_iff X p t ht x).mpr (hx t ht),
      (componentPeriod_zero_iff X p t ht y).mpr (hy t ht), add_zero]
  smul_mem' := by
    intro a x hx t ht
    apply (componentPeriod_zero_iff X p t ht _).mp
    rw [map_smul, (componentPeriod_zero_iff X p t ht x).mpr (hx t ht), smul_zero]

theorem observers_of_congruent (q : Nat) (v : AmbientClass X (2*p))
    (w : algebraicCycleClassSpan X p) (h : periodCongruent X p B q v w.val) :
    divisibleObservers X p B q v := by
  intro x hx lift
  have eq := h x hx
  rw [(algebraic_iff_lift_tests X p w.val).mp w.property x lift, sub_zero] at eq
  exact eq

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3600 in
/-- One rational cycle class, independent of the modulus, attains
every congruence allowed by the integral persistent observers. -/
theorem one_cycle_all_moduli [Finite I] (v : AmbientClass X (2*p)) :
    Exists fun w : algebraicCycleClassSpan X p =>
      forall q : Nat, periodCongruent X p B q v w.val <-> divisibleObservers X p B q v := by
  refine Exists.elim ((persistentSubspace X p).exists_projection_preserving_zspan B)
    (fun r hr => ?_)
  let F := rationalPeriod X p v
  let w := (periodEquiv X (2*p)).symm (F - F.comp r)
  have eq : rationalPeriod X p w = F - F.comp r :=
    (periodEquiv X (2*p)).apply_symm_apply _
  have alg : Membership.mem (algebraicCycleClassSpan X p) w := by
    apply (algebraic_iff_lift_tests X p w).mpr
    intro x lift
    rw [eq, LinearMap.sub_apply, LinearMap.comp_apply, hr.2.1 x lift, sub_self]
  refine Exists.intro (Subtype.mk w alg) ?_
  intro q
  refine Iff.intro (observers_of_congruent X p B q v (Subtype.mk w alg)) ?_
  intro h x hx
  change Exists fun z : Int => F x - rationalPeriod X p w x = (q:Rat) * z
  rw [eq, LinearMap.sub_apply, LinearMap.comp_apply, sub_sub_cancel]
  exact h _ (hr.2.2 x hx) (hr.1 x)

end
end LegendreTensor.Hodge
