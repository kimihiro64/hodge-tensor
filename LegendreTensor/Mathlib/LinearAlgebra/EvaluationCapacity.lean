/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.ProductGrowth
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Separating words in a space with small multiplication boundary

Use one test for each possible letter and value. The separating
products and a common multiple vanishing at every evaluation give
two independent families in the same power of the generating space.
-/

set_option autoImplicit false

open Module

namespace Submodule
noncomputable section

variable {F R Y I B : Type} [Field F] [CommRing R] [IsDomain R] [Algebra F R]
    [Fintype Y] [Fintype I] [Fintype B]

omit [IsDomain R] in
private theorem prod_power (A : Submodule F R) (u : I -> R)
    (h : forall i, Membership.mem A (u i)) :
    Membership.mem (A^Fintype.card I) (Finset.univ.prod u) := by
  classical
  suffices all : forall s : Finset I, Membership.mem (A^s.card) (s.prod u) from
    all Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Finset.prod_empty, Submodule.pow_zero]
    exact Submodule.one_le.mp le_rfl
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, pow_succ']
    exact Submodule.mul_mem_mul (h i) ih

omit [IsDomain R] [Fintype Y] in
private theorem make_peaks (w : Y -> I -> F) (sep : Function.Injective w)
    (alphabet : I -> B -> F) (hits : forall y i, Exists fun b => w y i = alphabet i b)
    (P : I -> R) (A : Submodule F R) (unit : Membership.mem A 1)
    (letters : forall i, Membership.mem A (P i)) (x : Y -> AlgHom F R F)
    (nodes : forall y i, x y (P i) = w y i) :
    Exists fun p : Y -> R =>
      (forall y, Membership.mem (A^Fintype.card (Prod I B)) (p y)) /\
      (forall y, Not (x y (p y) = 0)) /\
      forall y z, Not (z = y) -> x z (p y) = 0 := by
  classical
  let L (y : Y) (j : Prod I B) :=
    if w y j.1 = alphabet j.1 j.2 then (1 : R)
    else P j.1 - algebraMap F R (alphabet j.1 j.2)
  refine Exists.intro (fun y => Finset.univ.prod (L y)) (And.intro ?_ (And.intro ?_ ?_))
  next =>
    intro y
    apply prod_power
    intro j
    unfold L
    split
    next => exact unit
    next =>
      apply A.sub_mem (letters _)
      rw [Algebra.algebraMap_eq_smul_one]
      exact A.smul_mem _ unit
  next =>
    intro y
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    split
    next => simp
    next h => simpa [nodes, sub_eq_zero] using h
  next =>
    intro y z ne
    have someIndex : Exists fun i => Not (w y i = w z i) := by
      by_contra! no
      exact ne (sep (funext no).symm)
    refine Exists.elim someIndex fun i hi => Exists.elim (hits z i) fun b hb => ?_
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (i,b)) ?_
    have diff : Not (w y i = alphabet i b) := fun e => hi (e.trans hb.symm)
    simp [diff, nodes, hb]

set_option maxHeartbeats 950000 in
-- Show independence of both indexed families under the same evaluations.
private theorem double_peaks (A : Submodule F R) (fa : A.FG) (unit : Membership.mem A 1)
    (n : Nat) (p : Y -> R) (x : Y -> AlgHom F R F)
    (mem : forall y, Membership.mem (A^n) (p y))
    (nz : forall y, Not (x y (p y) = 0))
    (off : forall y z, Not (z = y) -> x z (p y) = 0)
    (a b : Y) (ne : Not (a = b)) :
    2 * Fintype.card Y <= finrank F (A^(2*(2*n)) : Submodule F R) := by
  classical
  let D := A^(2*n)
  let Q := D * D
  let g := p a * p b
  have nonzero (y : Y) : Not (p y = 0) := fun e => nz y (by rw [e, map_zero])
  have ng : Not (g = 0) := mul_ne_zero (nonzero a) (nonzero b)
  have vanish (y : Y) : x y g = 0 := by
    unfold g
    rw [map_mul]
    by_cases e : y = a
    next => rw [e, off b a ne, mul_zero]
    next => rw [off a y e, zero_mul]
  have one (m : Nat) : Membership.mem (A^m) 1 := by
    simpa only [one_pow] using Submodule.pow_mem_pow A unit m
  have mg : Membership.mem D g := by
    unfold D
    rw [two_mul, pow_add]
    exact Submodule.mul_mem_mul (mem a) (mem b)
  have mp (y : Y) : Membership.mem D (p y) := by
    unfold D
    rw [two_mul, pow_add]
    simpa only [mul_one] using Submodule.mul_mem_mul (mem y) (one n)
  let v : Sum Y Y -> Q := Sum.elim
    (fun y => Subtype.mk (p y) (by
      simpa only [mul_one] using Submodule.mul_mem_mul (mp y) (one (2*n))))
    (fun y => Subtype.mk (g * p y) (Submodule.mul_mem_mul mg (mp y)))
  let value (c : Y -> F) := Finset.univ.sum (fun i => HSMul.hSMul (c i) (p i))
  have recover (c : Y -> F) (y : Y) (e : x y (value c) = 0) : c y = 0 := by
    unfold value at e
    rw [map_sum, Finset.sum_eq_single y] at e
    next =>
      rw [map_smul, smul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_right (nz y)
    next =>
      intro z _ h
      rw [map_smul, off z y (Ne.symm h), smul_zero]
    next => exact fun h => False.elim (h (Finset.mem_univ _))
  have ind : LinearIndependent F v := by
    apply Fintype.linearIndependent_iff.mpr
    intro f rel
    let u := fun y => f (Sum.inl y)
    let w := fun y => f (Sum.inr y)
    have e := congrArg Q.subtype rel
    rw [map_sum, map_zero, Fintype.sum_sum_type] at e
    have split : value u + g * value w = 0 := by
      unfold value
      rw [Finset.mul_sum]
      simp only [map_smul] at e
      simpa only [u, w, v, Sum.elim_inl, Sum.elim_inr, Submodule.subtype_apply,
        mul_smul_comm] using e
    have left (y : Y) : u y = 0 := by
      apply recover
      have h := congrArg (x y) split
      rwa [map_add, map_mul, vanish, zero_mul, add_zero, map_zero] at h
    have z : value u = 0 := by simp [value, left]
    rw [z, zero_add] at split
    have right := (mul_eq_zero.mp split).resolve_left ng
    intro i
    cases i with
    | inl y => exact left y
    | inr y => exact recover w y (by rw [right, map_zero])
  have fq : FiniteDimensional F Q := Module.Finite.iff_fg.mpr ((fa.pow _).mul (fa.pow _))
  have h := ind.fintype_card_le_finrank
  rw [Fintype.card_sum] at h
  rw [two_mul, two_mul (2*n), pow_add]
  exact h

/-- Cardinality of any finite collection of different words evaluated
in one commutative domain at small actual multiplication boundary. -/
theorem evaluation_capacity (w : Y -> I -> F) (sep : Function.Injective w)
    (alphabet : I -> B -> F) (hits : forall y i, Exists fun b => w y i = alphabet i b)
    (P : I -> R) (A U V : Submodule F R) (fa : A.FG) [FiniteDimensional F V]
    (unit : Membership.mem A 1) (letters : forall i, Membership.mem A (P i))
    (inside : U <= V) (prod : U * A <= V)
    (pos : 0 < Fintype.card (Prod I B))
    (margin : (8 * Fintype.card (Prod I B) + 1) * (finrank F V - finrank F U) < finrank F V)
    (x : Y -> AlgHom F R F) (nodes : forall y i, x y (P i) = w y i) :
    Fintype.card Y <= finrank F V := by
  by_cases h : Subsingleton Y
  next => exact (Fintype.card_le_one_iff_subsingleton.mpr h).trans (by omega)
  have two : Exists fun a : Y => Exists fun b : Y => Not (a = b) := by
    by_contra! no
    exact h (Subsingleton.intro no)
  refine Exists.elim two fun a ha => Exists.elim ha fun b ne => ?_
  refine Exists.elim (make_peaks w sep alphabet hits P A unit letters x nodes) fun p hp => ?_
  have lo := double_peaks A fa unit _ p x hp.1 hp.2.1 hp.2.2 a b ne
  have hi := small_product_growth A U V fa inside prod (2*Fintype.card (Prod I B))
    (by omega) (by rw [<- mul_assoc 4 2]; exact margin)
  exact Nat.le_of_mul_le_mul_left (lo.trans hi) (by decide)

/-- The largest subspace of the register where all letter products stay inside it. -/
def productInterior (P : I -> R) (V : Submodule F R) : Submodule F R where
  carrier := {u | Membership.mem V u /\ forall i, Membership.mem V (u * P i)}
  zero_mem' := And.intro V.zero_mem (fun i => by rw [zero_mul]; exact V.zero_mem)
  add_mem' := fun hu hv => And.intro (V.add_mem hu.1 hv.1)
    (fun i => by rw [add_mul]; exact V.add_mem (hu.2 i) (hv.2 i))
  smul_mem' := fun c u hu => And.intro (V.smul_mem c hu.1)
    (fun i => by rw [smul_mul_assoc]; exact V.smul_mem c (hu.2 i))

/-- The loss uses the common multiplication domain itself, with no
choice of monomial basis or degree bound on the letters. -/
theorem interior_capacity (w : Y -> I -> F) (sep : Function.Injective w)
    (alphabet : I -> B -> F) (hits : forall y i, Exists fun b => w y i = alphabet i b)
    (P : I -> R) (V : Submodule F R) [FiniteDimensional F V]
    (pos : 0 < Fintype.card (Prod I B))
    (margin : (8 * Fintype.card (Prod I B) + 1) *
      (finrank F V - finrank F (productInterior P V)) < finrank F V)
    (x : Y -> AlgHom F R F) (nodes : forall y i, x y (P i) = w y i) :
    Fintype.card Y <= finrank F V := by
  let s := insert 1 (Set.range P)
  let A := Submodule.span F s
  have fa : A.FG := Submodule.fg_span ((Set.finite_range P).insert _)
  have prod : productInterior P V * A <= V := by
    apply Submodule.mul_le.mpr
    intro u hu
    have small : A <= V.comap (LinearMap.mulLeft F u) := by
      apply Submodule.span_le.mpr
      intro y hy
      change Membership.mem V (u*y)
      rcases hy with eq | some
      next => rw [eq, mul_one]; exact hu.1
      next =>
        refine Exists.elim some fun i hi => ?_
        rw [<- hi]
        exact hu.2 i
    exact fun _ hy => small hy
  exact evaluation_capacity w sep alphabet hits P A (productInterior P V) V fa
    (Submodule.subset_span (Set.mem_insert _ _))
    (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self _)))
    (fun _ h => h.1) prod pos margin x nodes

end
end Submodule
