/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-!
# Recovering an anticommuting operator from a rank-one commutator

The linear system is inspired by equations (4.8) and (4.9) in the
withdrawn manuscript on products of K3 surfaces. The arguments here
only concern the displayed algebraic hypotheses.
-/

set_option autoImplicit false

open Module
namespace LinearMap

variable {K R N : Type*} [Field K] [Ring R] [Algebra K R]
    [AddCommGroup N] [Module K N]

/-- A derivation of a family with central squares whose values all
lie on a single line detects an anticommuting operator. No condition
on the square of the vector representing the coefficient is needed. -/
theorem anticommute_of_line_commutator
    (G : LinearMap (RingHom.id K) N R) (f : Dual K N) (L U : R)
    (square : forall y, L * (G y * G y) = (G y * G y) * L)
    (eqn : forall y, L * G y - G y * L = HSMul.hSMul (f y) U)
    (t : N) (ht : Not (f t = 0)) :
    forall y, U * G y + G y * U = 0 := by
  have aux (y : N) (h : Not (f y = 0)) : U * G y + G y * U = 0 := by
    apply (smul_right_injective R h)
    change HSMul.hSMul (f y) (U * G y + G y * U) = HSMul.hSMul (f y) (0 : R)
    rw [smul_zero, smul_add, <- smul_mul_assoc, <- mul_smul_comm, <- eqn,
      sub_mul, mul_sub, mul_assoc L, mul_assoc (G y) L, square, mul_assoc (G y) (G y)]
    abel
  intro y
  by_cases zero : f y = 0
  next =>
    have h := aux (t + y) (by rw [map_add, zero, add_zero]; exact ht)
    rw [map_add, mul_add, add_mul, add_add_add_comm, aux t ht, zero_add] at h
    exact h
  next => exact aux y zero

/-- A nonzero commutator on a single line determines its direction
via a joint scalar commutant. Auxiliary operators remove multiplicity. -/
theorem line_commutator_rigidity {I : Type*}
    (G : LinearMap (RingHom.id K) N R) (B : I -> R)
    (D J : R) (inv : D * J = 1)
    (anti : forall y, J * G y + G y * J = 0)
    (auxJ : forall i, J * B i = B i * J)
    (joint : forall Z : R, (forall y, Z * G y = G y * Z) ->
      (forall i, Z * B i = B i * Z) ->
      Exists fun c : K => Z = HSMul.hSMul c (1 : R))
    (f : Dual K N) (L U : R)
    (square : forall y, L * (G y * G y) = (G y * G y) * L)
    (auxL : forall i, L * B i = B i * L)
    (auxG : forall y i, G y * B i = B i * G y)
    (eqn : forall y, L * G y - G y * L = HSMul.hSMul (f y) U)
    (t : N) (ht : Not (L * G t = G t * L)) :
    Exists fun c : K => Not (c = 0) /\ U = HSMul.hSMul c D := by
  have ne : Not (f t = 0) := by
    intro h
    apply ht
    apply sub_eq_zero.mp
    rw [eqn, h, zero_smul]
  have flip := anticommute_of_line_commutator G f L U square eqn t ne
  have rel (i : I) : U * B i = B i * U := by
    apply smul_right_injective R ne
    change HSMul.hSMul (f t) (U * B i) = HSMul.hSMul (f t) (B i * U)
    rw [<- smul_mul_assoc, <- mul_smul_comm, <- eqn, sub_mul, mul_sub,
      mul_assoc, auxG, <- mul_assoc, auxL, mul_assoc, mul_assoc (G t), auxL,
      <- mul_assoc (G t), auxG, mul_assoc]
  have left (y : N) : J * U * G y = G y * (J * U) := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_left (flip y), mul_neg, <- mul_assoc,
      eq_neg_of_add_eq_zero_left (anti y), neg_mul, neg_neg, mul_assoc]
  have right (i : I) : J * U * B i = B i * (J * U) := by
    rw [mul_assoc, rel, <- mul_assoc, auxJ, mul_assoc]
  refine Exists.elim (joint _ left right) (fun c hc => ?_)
  have out : U = HSMul.hSMul c D := by
    have h := congrArg (fun z : R => D * z) hc
    change D * (J * U) = D * HSMul.hSMul c (1 : R) at h
    rwa [<- mul_assoc, inv, one_mul, mul_smul_comm, mul_one] at h
  refine Exists.intro c (And.intro ?_ out)
  intro hz
  apply ht
  apply sub_eq_zero.mp
  rw [eqn, out, hz, zero_smul, smul_zero]

variable {H E M P : Type*} [AddCommGroup H] [Module K H]
    [AddCommGroup E] [Module K E] [AddCommGroup M] [Module K M]
    [AddCommGroup P] [Module K P]

/-- One scalar coordinate removes the scalar commutant. The map
into the middle space can be tested by the rank of its image. -/
theorem exists_commutator_of_rank_gap {I : Type*} [Module.Finite K H] [Module.Finite K M]
    (G : LinearMap (RingHom.id K) N R) (B : I -> R)
    (joint : forall Z : R, (forall y, Z * G y = G y * Z) ->
      (forall i, Z * B i = B i * Z) ->
      Exists fun c : K => Z = HSMul.hSMul c (1 : R))
    (ev : LinearMap (RingHom.id K) H E) (mark : LinearMap (RingHom.id K) H M)
    (L : LinearMap (RingHom.id K) H R) (coord : Dual K R) (unit : coord 1 = 1)
    (aux : forall z, ev z = 0 -> mark z = 0 -> forall i, L z * B i = B i * L z)
    (sep : forall z, ev z = 0 -> mark z = 0 -> L z = 0 -> z = 0)
    (gap : finrank K (range ev) + (finrank K M + 1) < finrank K H) :
    Exists fun z => ev z = 0 /\ mark z = 0 /\
      Exists fun t => Not (L z * G t = G t * L z) := by
  let A := ev.rangeRestrict.prod (mark.prod (coord.comp L))
  have notinj : Not (Function.Injective A) := by
    intro hi
    have dim := finrank_le_finrank_of_injective hi
    rw [finrank_prod, finrank_prod, finrank_self] at dim
    exact (not_le.mpr gap) dim
  by_contra no
  apply notinj
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro z hz
  have zero : ev z = 0 := congrArg (fun r => r.1.val) hz
  have cut : mark z = 0 := congrArg (fun r => r.2.1) hz
  have read : coord (L z) = 0 := congrArg (fun r => r.2.2) hz
  have van (t : N) : L z * G t = G t * L z := by
    by_contra h
    exact no (Exists.intro z (And.intro zero (And.intro cut (Exists.intro t h))))
  refine Exists.elim (joint _ van (aux z zero cut)) (fun c hc => ?_)
  apply sep z zero cut
  rw [hc, map_smul, unit, smul_eq_mul, mul_one] at read
  rw [hc, read, zero_smul]

/-- Defect in a middle-space bound limits the invisible part of
the trace. The first kernel is that of the full composite. -/
theorem trace_kernel_le_of_composite [Module.Finite K H] [Module.Finite K E]
    (ev : LinearMap (RingHom.id K) H E) (tr : LinearMap (RingHom.id K) E P)
    (a d : Nat) (cap : finrank K (ker (tr.comp ev)) <= a)
    (budget : finrank K E + a <= finrank K H + d) : finrank K (ker tr) <= d := by
  have le : finrank K (range (tr.comp ev)) <= finrank K (range tr) :=
    Submodule.finrank_mono (range_comp_le_range ev tr)
  have f := finrank_range_add_finrank_ker (tr.comp ev)
  have g := finrank_range_add_finrank_ker tr
  omega

/-- On the image of evaluation the rank budget need only bound
the evaluation rank, even when the middle space is much larger. -/
theorem trace_zero_of_mem_range [Module.Finite K H]
    (ev : LinearMap (RingHom.id K) H E) (tr : LinearMap (RingHom.id K) E P)
    (a : Nat) (cap : finrank K (ker (tr.comp ev)) <= a)
    (budget : finrank K (range ev) + a <= finrank K H)
    (x : E) (mem : Membership.mem (range ev) x) (zero : tr x = 0) : x = 0 := by
  have h := finrank_range_add_finrank_ker ev
  have same : ker ev = ker (tr.comp ev) :=
    Submodule.eq_of_le_of_finrank_le (ker_le_ker_comp ev tr) (by omega)
  refine Exists.elim mem (fun y hy => ?_)
  subst x
  apply mem_ker.mp
  rw [same]
  exact mem_ker.mpr zero

/-- One extra dimension already permits a nonzero invisible class
in the middle space, even with saturation on the evaluation image. -/
theorem trace_defect_one (K : Type*) [Field K] (a : Nat) :
    Exists fun ev : LinearMap (RingHom.id K) (Prod K (Fin a -> K)) (Prod K K) =>
    Exists fun tr : LinearMap (RingHom.id K) (Prod K K) K =>
      finrank K (ker (tr.comp ev)) = a /\
      finrank K (Prod K K) + a = finrank K (Prod K (Fin a -> K)) + 1 /\
      finrank K (range ev) + a <= finrank K (Prod K (Fin a -> K)) /\
      Not (Function.Injective tr) := by
  let f := fst K K (Fin a -> K)
  let ev := f.prod (0 : LinearMap (RingHom.id K) (Prod K (Fin a -> K)) K)
  let tr := fst K K K
  have onto : Function.Surjective f := fun t => Exists.intro (t, 0) rfl
  have dims : finrank K (Prod K (Fin a -> K)) = 1 + a := by
    rw [finrank_prod, finrank_self, finrank_pi, Fintype.card_fin]
  refine Exists.intro ev (Exists.intro tr (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  next =>
    have h := finrank_range_add_finrank_ker f
    rw [range_eq_top.mpr onto, finrank_top, finrank_self, dims] at h
    change finrank K (ker f) = a
    omega
  next => rw [dims, finrank_prod, finrank_self]; omega
  next =>
    have le : ker f <= ker ev := by
      intro y hy
      apply mem_ker.mpr
      exact Prod.ext (mem_ker.mp hy) rfl
    have h := Submodule.finrank_mono le
    have e := finrank_range_add_finrank_ker ev
    have g := finrank_range_add_finrank_ker f
    rw [range_eq_top.mpr onto, finrank_top, finrank_self, dims] at g
    omega
  next =>
    intro inj
    have ne : (1 : K) = 0 :=
      congrArg Prod.snd (inj (show tr (0, 1) = tr (0, 0) from rfl))
    exact one_ne_zero ne

end LinearMap
