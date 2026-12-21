/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Testing simultaneous residues through a presentation

A section lifting problem has a boundary map. Its target is tested
by a second space of sections. Testing products alone can miss some
of these sections. We prove a criterion for completeness using two
successive exact pairs and a surjective multiplication on the dual
side. It gives a simultaneous lift from the original tensor relations.

The last results construct two independent directions in a relation
space at a sample with prescribed nonzero residue weights.
-/

set_option autoImplicit false
open Module

namespace ResiduePresentation

variable {K H J : Type*} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup J] [Module K J]

/-- Prove surjectivity of the first arrow by checking a square on
the dual of the final arrow. Neither vertical map needs an inverse. -/
theorem products_onto {A B X Y : Type*}
    (prod : A -> B) (boundary : B -> H) (nextMap : LinearMap (RingHom.id K) H J)
    (first : Function.Exact prod boundary) (second : Function.Exact boundary nextMap)
    (mult : X -> Y) (upper : X -> Module.Dual K J) (lower : Y -> Module.Dual K H)
    (onto : Function.Surjective mult) (quotient : Function.Surjective lower)
    (comm : forall x, nextMap.dualMap (upper x) = lower (mult x)) :
    Function.Surjective prod := by
  have inj : Function.Injective nextMap := by
    apply LinearMap.dualMap_surjective_iff.mp
    intro f
    refine (quotient f).elim fun y hy => ?_
    refine (onto y).elim fun x hx => Exists.intro (upper x) ?_
    rw [comm, hx, hy]
  intro b
  apply (first b).mp
  apply inj
  rw [second.apply_apply_eq_zero, map_zero]

variable {P I U : Type*} [Fintype P] [Fintype I] [AddCommGroup U] [Module K U]

/-- Simultaneous separation of all coordinates by the dual pairing. -/
theorem dual_test (x : I -> U) :
    (forall f : I -> Module.Dual K U, Finset.univ.sum (fun i => f i (x i)) = 0) <->
      forall i, x i = 0 := by
  classical
  constructor
  next =>
    intro test i
    by_contra nz
    refine (Module.Projective.exists_dual_ne_zero K nz).elim fun d hd => hd ?_
    have h := test (fun j => if j = i then d else 0)
    rw [Finset.sum_eq_single i] at h
    next => simpa using h
    next =>
      intro j _ hj
      simp [hj]
    next => simp
  next =>
    intro h f
    simp only [h, map_zero, Finset.sum_const_zero]

/-- The product test is necessary and sufficient for lifting the
entire datum, including any components absent from the product test. -/
theorem lift_iff {B D L X Y Z : Type*} [AddCommGroup Z] [Module K Z]
    (lift : L -> D) (obstruction : D -> Z)
    (row : Function.Exact lift obstruction)
    (test : B -> Module.Dual K Z) (full : Function.Surjective test)
    (prod : (I -> Module.Dual K U) -> B)
    (boundary : B -> H) (nextMap : LinearMap (RingHom.id K) H J)
    (first : Function.Exact prod boundary) (second : Function.Exact boundary nextMap)
    (mult : X -> Y) (upper : X -> Module.Dual K J) (lower : Y -> Module.Dual K H)
    (onto : Function.Surjective mult) (quotient : Function.Surjective lower)
    (comm : forall x, nextMap.dualMap (upper x) = lower (mult x))
    (a : P -> U) (d : D) (v : I -> P -> K)
    (compute : forall f, test (prod f) (obstruction d) =
      Finset.univ.sum fun i => Finset.univ.sum fun p => v i p * f i (a p)) :
    (exists s, lift s = d) <->
      forall i, Finset.univ.sum (fun p => HSMul.hSMul (v i p) (a p)) = 0 := by
  have cover := products_onto prod boundary nextMap first second mult upper lower
    onto quotient comm
  have pair (f : I -> Module.Dual K U) : test (prod f) (obstruction d) =
      Finset.univ.sum fun i =>
        f i (Finset.univ.sum fun p => HSMul.hSMul (v i p) (a p)) := by
    simp only [compute, map_sum, map_smul, smul_eq_mul]
  rw [<- dual_test (K := K)]
  constructor
  next =>
    intro got f
    have zero := (row d).mpr got
    rw [<- pair, zero, map_zero]
  next =>
    intro h
    apply (row d).mp
    by_contra nz
    refine (Module.Projective.exists_dual_ne_zero K nz).elim fun e he => he ?_
    refine (full e).elim fun b hb => ?_
    refine (cover b).elim fun f hf => ?_
    rw [<- hb, <- hf, pair, h]

section Plane

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- A coordinate vector corrected at p to annihilate v. -/
def direction (v : T -> K) (p q i : T) : K :=
  (if i = q then 1 else 0) - (if i = p then v q / v p else 0)

/-- The two columns of the row inclusion in a frame chosen at the
sample. The first column carries the prescribed residues. -/
def rowAt (v : T -> K) (q i : T) : Prod K K :=
  (v i, if i = q then 1 else 0)

/-- Contract any list of rows with the same corrected direction. -/
theorem direction_sum {A : Type*} [AddCommGroup A] [Module K A]
    (v : T -> K) (p q : T) (a : T -> A) :
    Finset.univ.sum (fun i => HSMul.hSMul (direction v p q i) (a i)) =
      a q - HSMul.hSMul (v q / v p) (a p) := by
  simp only [direction, sub_smul, ite_smul, zero_smul, one_smul,
    Finset.sum_sub_distrib, Fintype.sum_ite_eq']

/-- Use the tangent direction to enforce the relation and the normal
direction to produce exactly the prescribed second coordinate. -/
theorem directions (v : T -> K) (p q r : T) (hp : Not (v p = 0))
    (pq : Not (p = q)) (rq : Not (r = q)) :
    Finset.univ.sum (fun i => HSMul.hSMul (direction v p r i) (rowAt v q i)) = 0 /\
    Finset.univ.sum (fun i => HSMul.hSMul (direction v p q i) (rowAt v q i)) =
      (0, 1) := by
  rw [direction_sum, direction_sum]
  have cancel (i : T) : v i / v p * v p = v i := by
    rw [div_eq_mul_inv, mul_assoc, show Inv.inv (v p) * v p = 1 by simp [hp], mul_one]
  constructor
  next =>
    apply Prod.ext <;> simp [rowAt, pq, rq, cancel]
  next =>
    apply Prod.ext <;> simp [rowAt, pq, cancel]

/-- The same normal direction reads the original weights from
the signed two-row minors, simultaneously for every output. -/
theorem signed_minor (v : T -> K) (p q : T) (hp : Not (v p = 0))
    (pq : Not (p = q)) (l : T) :
    Finset.univ.sum (fun i => direction v p q i *
      ((rowAt v q i).2 * v l - (rowAt v q l).2 * v i)) = v l := by
  have h := direction_sum v p q (fun i =>
    (rowAt v q i).2 * v l - (rowAt v q l).2 * v i)
  simp only [smul_eq_mul] at h
  rw [h]
  simp only [rowAt, ite_true, ite_eq_right pq, one_mul, zero_mul, zero_sub,
    mul_neg, sub_neg_eq_add]
  have cancel : v q / v p * v p = v q := by
    rw [div_eq_mul_inv, mul_assoc, show Inv.inv (v p) * v p = 1 by simp [hp], mul_one]
  rw [mul_left_comm, cancel, sub_add_cancel]

end Plane

end ResiduePresentation
