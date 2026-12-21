/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Independent observations of an alternating array

Contract each column of a vector-valued alternating array with the
same list of residuals, using a bilinear pairing. If the residuals
are all proportional, their coefficients give a dependence of the
observations. This works in characteristic two as well.

A common linear correction to the residuals may be invisible because
it factors through a relation among the original coefficients. Rank
bounds then apply after each such correction.
-/

set_option autoImplicit false
open Module

namespace SkewObservation

variable {K I H V Y U Z : Type*} [Field K]
    [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]

/-- Cancel both orientations of every pair, without dividing by two. -/
theorem sum_square_zero (a : I -> I -> U) (diag : forall i, a i i = 0)
    (skew : forall i j, a i j = -a j i) (s : Finset I) :
    s.sum (fun j => s.sum fun i => a i j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have edge : s.sum (fun i => a i k) = -s.sum (fun i => a k i) := by
      rw [<- Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => skew i k
    simp only [Finset.sum_insert hk, diag, zero_add, Finset.sum_add_distrib, ih,
      add_zero, edge, neg_add_cancel]

variable [Fintype I]

/-- Apply a common bilinear pairing to the residuals and one column. -/
def observe (b : LinearMap (RingHom.id K) V (LinearMap (RingHom.id K) Y U))
    (p : I -> I -> Y) (r : I -> V) (j : I) : U :=
  Finset.univ.sum fun i => b (r i) (p i j)

/-- The same coefficients that represent a proportional family
annihilate its observations. -/
theorem proportional_relation
    (b : LinearMap (RingHom.id K) V (LinearMap (RingHom.id K) Y U))
    (p : I -> I -> Y) (diag : forall i, p i i = 0)
    (skew : forall i j, p i j = -p j i)
    (r : I -> V) (v : V) (c : I -> K) (prop : forall i, HSMul.hSMul (c i) v = r i) :
    Finset.univ.sum (fun j => HSMul.hSMul (c j) (observe b p r j)) = 0 := by
  simp only [observe, Finset.smul_sum]
  apply sum_square_zero
  next =>
    intro i
    rw [diag, map_zero, smul_zero]
  next =>
    intro i j
    rw [<- prop i, <- prop j, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, skew i j, map_neg, smul_neg, smul_neg, smul_comm]

/-- Independence rules out every residual map of rank at most one. -/
theorem residual_rank [Nonempty I] [Module.Finite K H]
    (b : LinearMap (RingHom.id K) V (LinearMap (RingHom.id K) Y U))
    (p : I -> I -> Y) (diag : forall i, p i i = 0)
    (skew : forall i j, p i j = -p j i)
    (t : I -> H) (r : LinearMap (RingHom.id K) H V)
    (ind : LinearIndependent K (observe b p (fun i => r (t i)))) :
    2 <= finrank K (LinearMap.range r) := by
  by_contra small
  have dim : finrank K (LinearMap.range r) <= 1 := by omega
  refine (finrank_le_one_iff.mp dim).elim fun v hv => ?_
  choose c hc using fun i => hv (r.rangeRestrict (t i))
  have prop (i : I) : HSMul.hSMul (c i) v.val = r (t i) := congrArg Subtype.val (hc i)
  have rel := proportional_relation b p diag skew _ v.val c prop
  have zero := Fintype.linearIndependent_iff.mp ind c rel
  apply Nonempty.elim (inferInstance : Nonempty I)
  intro j
  apply ind.ne_zero j
  apply Finset.sum_eq_zero
  intro i _
  change b (r (t i)) (p i j) = 0
  rw [<- prop i, zero i, zero_smul, map_zero, LinearMap.zero_apply]

variable [AddCommGroup Z] [Module K Z]

/-- A single correction respects the entire observation if its
pairing factors through the multiplication giving the column relations. -/
theorem observe_add
    (b : LinearMap (RingHom.id K) V (LinearMap (RingHom.id K) Y U))
    (p : I -> I -> Y) (t : I -> H) (r e : LinearMap (RingHom.id K) H V)
    (mul : H -> Y -> Z)
    (rel : forall j, Finset.univ.sum (fun i => mul (t i) (p i j)) = 0)
    (f : LinearMap (RingHom.id K) Z U)
    (fac : forall h y, b (e h) y = f (mul h y)) :
    observe b p (fun i => (r + e) (t i)) = observe b p (fun i => r (t i)) := by
  funext j
  simp only [observe, LinearMap.add_apply, map_add, fac, Finset.sum_add_distrib,
    <- map_sum, rel j, map_zero, add_zero]

/-- The kernel of any one corrected map costs as many extra
coefficient dimensions as its dimension. -/
theorem corrected_gap [Nonempty I] [Module.Finite K H]
    (b : LinearMap (RingHom.id K) V (LinearMap (RingHom.id K) Y U))
    (p : I -> I -> Y) (diag : forall i, p i i = 0)
    (skew : forall i j, p i j = -p j i)
    (t : I -> H) (r e : LinearMap (RingHom.id K) H V)
    (mul : H -> Y -> Z)
    (rel : forall j, Finset.univ.sum (fun i => mul (t i) (p i j)) = 0)
    (f : LinearMap (RingHom.id K) Z U)
    (fac : forall h y, b (e h) y = f (mul h y))
    (ind : LinearIndependent K (observe b p (fun i => r (t i)))) :
    finrank K (LinearMap.ker (r + e)) + 2 <= finrank K H := by
  rw [<- observe_add b p t r e mul rel f fac] at ind
  have h := residual_rank b p diag skew t (r + e) ind
  have eq := (r + e).finrank_range_add_finrank_ker
  omega

/-- If even one nonzero coefficient can be lifted by a compatible
correction, at least three coefficient dimensions are necessary. -/
theorem three_le [Nonempty I] [Module.Finite K H]
    (b : LinearMap (RingHom.id K) V (LinearMap (RingHom.id K) Y U))
    (p : I -> I -> Y) (diag : forall i, p i i = 0)
    (skew : forall i j, p i j = -p j i)
    (t : I -> H) (r e : LinearMap (RingHom.id K) H V)
    (mul : H -> Y -> Z)
    (rel : forall j, Finset.univ.sum (fun i => mul (t i) (p i j)) = 0)
    (f : LinearMap (RingHom.id K) Z U)
    (fac : forall h y, b (e h) y = f (mul h y))
    (ind : LinearIndependent K (observe b p (fun i => r (t i))))
    (h : H) (nz : Not (h = 0)) (lift : r h + e h = 0) :
    3 <= finrank K H := by
  have bound := corrected_gap b p diag skew t r e mul rel f fac ind
  have pos : 0 < finrank K (LinearMap.ker (r + e)) := by
    rw [finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
    intro eq
    have inj := LinearMap.ker_eq_bot.mp eq
    apply nz
    apply inj
    rw [map_zero, LinearMap.add_apply, lift]
  omega

end SkewObservation
