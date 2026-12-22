/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small expansion under multiplication in an integral domain

A common subspace on which the generators take values in the memory
space controls the dimensions of all low powers of the generating space.
The intersection argument is the vector space version of the Petridis
argument for finite sets.
-/

set_option autoImplicit false

open Module

namespace Submodule
noncomputable section

variable {F R : Type} [Field F] [CommRing R] [IsDomain R] [Algebra F R]

private theorem translate_dim (x : R) (hx : Not (x = 0)) (P : Submodule F R) :
    finrank F (P.map (LinearMap.mulLeft F x)) = finrank F P :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft F x)
    (fun a b eq => sub_eq_zero.mp ((mul_eq_zero.mp (show x * (a-b) = 0 by
      rw [mul_sub]; exact sub_eq_zero.mpr eq)).resolve_left hx)) P).finrank_eq.symm

omit [IsDomain R] in
private theorem prod_translate (x : R) (P : Submodule F R) :
    Submodule.span F {x} * P = P.map (LinearMap.mulLeft F x) := by
  ext y
  exact Submodule.mem_span_singleton_mul

omit [IsDomain R] in
private theorem min_boundary (A U : Submodule F R) [FiniteDimensional F U] (l : Nat)
    (start : l * finrank F (U * A) < (l + 1) * finrank F U) :
    Exists fun W : Submodule F R => W <= U /\ 0 < finrank F W /\
      forall E : Submodule F R, E <= W ->
        l * finrank F (W * A) + (l + 1) * finrank F E <=
        (l + 1) * finrank F W + l * finrank F (E * A) := by
  classical
  let score (P : Submodule F R) := (l + 1) * finrank F P - l * finrank F (P * A)
  let P := fun n => Exists fun E : Submodule F R => E <= U /\ score E = n
  let N := (l + 1) * finrank F U
  have bound (E) (h : E <= U) : score E <= N :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono h))
  have top : P (Nat.findGreatest P N) :=
    Nat.findGreatest_spec (bound U le_rfl) (Exists.intro U (And.intro le_rfl rfl))
  refine Exists.elim top fun W hw => Exists.intro W (And.intro hw.1 ?_)
  have high (E) (h : E <= U) : score E <= score W := by
    rw [hw.2]
    exact Nat.le_findGreatest (bound E h) (Exists.intro E (And.intro h rfl))
  have yes := high U le_rfl
  unfold score at yes
  constructor
  next =>
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero, Nat.mul_zero] at yes
    omega
  next =>
    intro E he
    have q := high E (he.trans hw.1)
    unfold score at q
    omega

set_option maxHeartbeats 1000000 in
-- Compare the two translated intersections in one dimension calculation.
private theorem multiply_minimizer (W A : Submodule F R) [FiniteDimensional F W]
    (fa : A.FG) (l : Nat)
    (minim : forall E : Submodule F R, E <= W ->
      l * finrank F (W * A) + (l + 1) * finrank F E <=
      (l + 1) * finrank F W + l * finrank F (E * A))
    (B : Submodule F R) (fb : B.FG) :
    l * finrank F (B * W * A) <= (l + 1) * finrank F (B * W) := by
  refine Submodule.fg_sup_span_induction
    (motive := fun (C : Submodule F R) _ =>
      l * finrank F (C * W * A) <= (l + 1) * finrank F (C * W))
    ?_ ?_ B fb
  next => rw [Submodule.bot_mul, Submodule.bot_mul, finrank_bot, mul_zero, mul_zero]
  next =>
    intro C x fc ih
    by_cases hx : x = 0
    next => rw [hx, Submodule.span_zero_singleton, sup_bot_eq]; exact ih
    let f := LinearMap.mulLeft F x
    let D := C * W
    let E := Min.min W (D.comap f)
    have ed : E <= W := inf_le_left
    have fw := Module.Finite.iff_fg.mp (inferInstance : FiniteDimensional F W)
    have fd : FiniteDimensional F D := Module.Finite.iff_fg.mpr (fc.mul fw)
    have fwa : FiniteDimensional F (W * A) := Module.Finite.iff_fg.mpr (fw.mul fa)
    have fda : FiniteDimensional F (D * A) := Module.Finite.iff_fg.mpr ((fc.mul fw).mul fa)
    have inside : (E * A).map f <= Min.min ((W * A).map f) (D * A) := by
      apply le_inf
      next =>
        apply Submodule.map_mono
        exact Submodule.mul_le.mpr (fun _ he _ ha => Submodule.mul_mem_mul (ed he) ha)
      next =>
        apply Submodule.map_le_iff_le_comap.mpr
        apply Submodule.mul_le.mpr
        intro u hu v hv
        change Membership.mem (D * A) (x * (u * v))
        rw [<- mul_assoc]
        exact Submodule.mul_mem_mul (show Membership.mem D (x*u) from hu.2) hv
    have one := Submodule.finrank_sup_add_finrank_inf_eq (W.map f) D
    have two := Submodule.finrank_sup_add_finrank_inf_eq ((W * A).map f) (D * A)
    have cap := Submodule.finrank_mono inside
    rw [Submodule.map_inf_eq_map_inf_comap, translate_dim x hx, translate_dim x hx] at one
    rw [translate_dim x hx] at two cap
    rw [Submodule.sup_mul, sup_comm, Submodule.sup_mul, mul_assoc, prod_translate,
      prod_translate]
    change l * finrank F (Max.max ((W * A).map f) (D * A) : Submodule F R) <=
      (l + 1) * finrank F (Max.max (W.map f) D : Submodule F R)
    change finrank F (Max.max (W.map f) D : Submodule F R) + finrank F E =
      finrank F W + finrank F D at one
    change l * finrank F (D * A) <= (l + 1) * finrank F D at ih
    linarith only [congrArg (fun n : Nat => (l + 1)*n) one,
      congrArg (fun n : Nat => l*n) two, Nat.mul_le_mul_left l cap, minim E ed, ih]

/-- If a subspace of small codimension in the memory space stays
inside it on multiplication by all generators, then low powers of
the generators have dimension at most twice the memory. -/
theorem small_product_growth (A U V : Submodule F R) (fa : A.FG)
    [FiniteDimensional F V] (inside : U <= V) (prod : U * A <= V)
    (k : Nat) (pos : 0 < k)
    (margin : (4*k+1) * (finrank F V - finrank F U) < finrank F V) :
    finrank F (A^(2*k) : Submodule F R) <= 2 * finrank F V := by
  have fu := Submodule.finiteDimensional_of_le inside
  let l := 4*k
  have lp : 0 < l := by unfold l; omega
  have start : l * finrank F (U * A) < (l + 1) * finrank F U := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Submodule.finrank_mono prod)) ?_
    rw [Nat.mul_sub] at margin
    unfold l
    rw [add_mul, one_mul] at margin
    omega
  refine Exists.elim (min_boundary A U l start) fun W hw => ?_
  have fw := Submodule.finiteDimensional_of_le hw.1
  let d := fun n : Nat => finrank F (A^n * W)
  have recu (n : Nat) : l * d (n+1) <= (l + 1)*d n := by
    have h := multiply_minimizer W A fa l hw.2.2 _ (fa.pow n)
    unfold d
    rwa [pow_succ, mul_right_comm (A^n) A W]
  have bound (n : Nat) (hn : n <= 2*k) : l * d n <= (l+2*n) * finrank F W := by
    induction n with
    | zero => unfold d; rw [Submodule.pow_zero, Submodule.one_mul, mul_zero, add_zero]
    | succ n ih =>
      have prev := ih (by omega)
      have cap : d n <= 2 * finrank F W := by
        apply Nat.le_of_mul_le_mul_left _ lp
        rw [<- mul_assoc]
        exact prev.trans (Nat.mul_le_mul_right _ (by unfold l; omega))
      linarith only [prev, cap, recu n]
  have top : d (2*k) <= 2 * finrank F W := by
    apply Nat.le_of_mul_le_mul_left _ lp
    rw [<- mul_assoc]
    exact (bound _ le_rfl).trans (Nat.mul_le_mul_right _ (by unfold l; omega))
  have nz : Not (W = Bot.bot) := by
    intro e
    have h := hw.2.1
    rw [e, finrank_bot] at h
    omega
  refine Exists.elim (Submodule.exists_mem_ne_zero_of_ne_bot nz) fun x hx => ?_
  have fd : FiniteDimensional F (A^(2*k) * W) :=
    Module.Finite.iff_fg.mpr ((fa.pow _).mul (Module.Finite.iff_fg.mp fw))
  have inc : (A^(2*k)).map (LinearMap.mulLeft F x) <= A^(2*k) * W := by
    intro z hz
    refine Exists.elim hz fun y hy => ?_
    rw [<- hy.2]
    change Membership.mem _ (x*y)
    rw [mul_comm x]
    exact Submodule.mul_mem_mul hy.1 hx.1
  rw [<- translate_dim x hx.2 (A^(2*k))]
  exact (Submodule.finrank_mono inc).trans
    (top.trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono (hw.1.trans inside))))

end
end Submodule
