/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Detecting a common relation after restriction

At each interpolation point the coefficients of a relation are
annihilated by one jet map. A relation among independent sections
cannot use a single coefficient direction when multiplication by
a nonzero coefficient is injective. Thus a nonzero observed family
needs two extra dimensions beyond the rank of the jet at some point.

Separate the restriction of each column from the simultaneous
observation. Descent along the columns must preserve the common
value equation before applying the observation. The last result
bounds the dimension of the whole observed family by the dimension
of the space of simultaneous relations.
-/

set_option autoImplicit false
open Module

namespace ContactRelations

variable {K I V J U Z : Type*} [Field K] [Fintype I]
    [AddCommGroup V] [Module K V] [AddCommGroup J] [Module K J]
    [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z]

/-- A single coefficient direction cannot support a nonzero relation. -/
theorem proportional_zero
    (mul : LinearMap (RingHom.id K) V (LinearMap (RingHom.id K) J U))
    (regular : forall v, Not (v = 0) -> Function.Injective (mul v))
    (j : I -> J) (ind : LinearIndependent K j)
    (a : I -> V) (rel : Finset.univ.sum (fun i => mul (a i) (j i)) = 0)
    (v : V) (c : I -> K) (prop : forall i, HSMul.hSMul (c i) v = a i) :
    a = 0 := by
  by_cases hv : v = 0
  next =>
    funext i
    rw [<- prop i, hv, smul_zero]
    rfl
  next =>
    have eq : Finset.univ.sum (fun i => HSMul.hSMul (c i) (j i)) = 0 := by
      apply regular v hv
      rw [map_sum, map_zero]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) rel
      rw [<- prop i, map_smul, map_smul, LinearMap.smul_apply]
    funext i
    rw [<- prop i, Fintype.linearIndependent_iff.mp ind c eq i, zero_smul]
    rfl

/-- This tests the entire jet, with no requirement that its separate
coordinates give independent conditions. -/
theorem jet_rank_gap [Module.Finite K V]
    (mul : LinearMap (RingHom.id K) V (LinearMap (RingHom.id K) J U))
    (regular : forall v, Not (v = 0) -> Function.Injective (mul v))
    (j : I -> J) (ind : LinearIndependent K j)
    (a : I -> V) (rel : Finset.univ.sum (fun i => mul (a i) (j i)) = 0)
    (jet : LinearMap (RingHom.id K) V Z) (vanish : forall i, jet (a i) = 0)
    (nonzero : Not (a = 0)) : finrank K (LinearMap.range jet) + 2 <= finrank K V := by
  by_contra small
  have dim : finrank K (LinearMap.ker jet) <= 1 := by
    have h := jet.finrank_range_add_finrank_ker
    omega
  refine (finrank_le_one_iff.mp dim).elim fun v hv => ?_
  have aux (i : I) : exists c : K, HSMul.hSMul c v.val = a i := by
    let w : LinearMap.ker jet := Subtype.mk (a i) (LinearMap.mem_ker.mpr (vanish i))
    refine (hv w).elim fun c hc => Exists.intro c ?_
    exact congrArg Subtype.val hc
  choose c hc using aux
  exact nonzero (proportional_zero mul regular j ind a rel v.val c hc)

variable {B E P R X Y W : Type*}

/-- Descend the columns first, then recover the joint value equation
by injectivity. No independence of the observed outputs is required. -/
theorem observe_zero
    [Zero R] [Zero X] [Zero Y] [Zero W]
    (restrict : E -> R) (pull : P -> E)
    (descend : forall e, restrict e = 0 -> exists p, pull p = e)
    (value : (B -> E) -> X) (base : (B -> P) -> Y) (inc : Y -> X)
    (emb : Function.Injective inc) (zero : inc 0 = 0)
    (comm : forall v, value (fun b => pull (v b)) = inc (base v))
    (obs : (B -> E) -> W)
    (kill : forall v, base v = 0 -> obs (fun b => pull (v b)) = 0)
    (e : B -> E) (he : value e = 0) (res : forall b, restrict (e b) = 0) :
    obs e = 0 := by
  choose v hv using fun b => descend (e b) (res b)
  have eq : (fun b => pull (v b)) = e := funext hv
  have h : base v = 0 := emb (by rw [<- comm, eq, he, zero])
  rw [<- eq]
  exact kill v h

variable [Zero X] [Zero Y] [Zero W]

/-- A nonzero observation needs a nonzero relation at a common index,
with room for two coefficient directions beyond the imposed jets. -/
theorem visible_requires_gap [Module.Finite K V]
    (mul : LinearMap (RingHom.id K) V (LinearMap (RingHom.id K) J U))
    (regular : forall v, Not (v = 0) -> Function.Injective (mul v))
    (j : I -> J) (ind : LinearIndependent K j)
    (restrict : E -> I -> V) (pull : P -> E)
    (descend : forall e, restrict e = 0 -> exists p, pull p = e)
    (value : (B -> E) -> X) (base : (B -> P) -> Y) (inc : Y -> X)
    (emb : Function.Injective inc) (zero : inc 0 = 0)
    (comm : forall v, value (fun b => pull (v b)) = inc (base v))
    (obs : (B -> E) -> W)
    (kill : forall v, base v = 0 -> obs (fun b => pull (v b)) = 0)
    (e : B -> E) (he : value e = 0) (visible : Not (obs e = 0))
    (jet : B -> LinearMap (RingHom.id K) V Z)
    (rel : forall b, Finset.univ.sum (fun i => mul (restrict (e b) i) (j i)) = 0)
    (vanish : forall b i, jet b (restrict (e b) i) = 0) :
    exists b, And (Not (restrict (e b) = 0))
      (finrank K (LinearMap.range (jet b)) + 2 <= finrank K V) := by
  by_contra fail
  apply visible
  apply observe_zero restrict pull descend value base inc emb zero comm obs kill e he
  intro b
  by_contra nonzero
  exact fail (Exists.intro b (And.intro nonzero
    (jet_rank_gap mul regular j ind _ (rel b) _ (vanish b) nonzero)))

/-- A bound for a whole linear family. Take S to be the space satisfying
all the pointwise relations together with any known cross relations.
The bound measures the dimension of the image of the family, independently
of the rank of any one observed tensor. -/
theorem observation_bound {A D T : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup D] [Module K D] [AddCommGroup T] [Module K T]
    [Module.Finite K A] [Module.Finite K D]
    (r : LinearMap (RingHom.id K) A D) (f : LinearMap (RingHom.id K) A T)
    (S : Submodule K D) (mem : forall a, Membership.mem S (r a))
    (kill : forall a, r a = 0 -> f a = 0) :
    finrank K (LinearMap.range f) <= finrank K S := by
  have hker : LinearMap.ker r <= LinearMap.ker f := by
    intro a ha
    exact LinearMap.mem_ker.mpr (kill a (LinearMap.mem_ker.mp ha))
  have him : LinearMap.range r <= S := by
    intro d hd
    refine (LinearMap.mem_range.mp hd).elim fun a ha => ?_
    rw [<- ha]
    exact mem a
  have first := Submodule.finrank_mono hker
  have second := Submodule.finrank_mono him
  have hr := r.finrank_range_add_finrank_ker
  have hf := f.finrank_range_add_finrank_ker
  omega

end ContactRelations
