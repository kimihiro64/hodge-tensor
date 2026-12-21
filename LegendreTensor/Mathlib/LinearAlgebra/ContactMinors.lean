/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.ContactRelations
import Mathlib.Tactic.Ring.Basic

/-!
# Two-row minors and relations with common coefficients

At an evaluation point the coefficients of the alternating array are
minors of the same two rows. Eliminate a nonzero pivot from each row.
The residual relations vanish under one more test than the original
ones. If all residuals vanished identically, the pivot column would
be a proportional relation. This gives a stronger dimension bound.

For the case of a common line, a separate estimate counts the span
of two subspaces of products with a prescribed overlap.
-/

set_option autoImplicit false
open Module

namespace ContactRelations

variable {I K V J U Z : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup J] [Module K J]
    [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z]

/-- The pivot relation at one point uses the same two rows throughout. -/
theorem minor_pivot (x y : I -> K) (D : I -> I -> K)
    (h : forall i k, D i k = x i * y k - y i * x k) (p q i k : I) :
    D p q * D i k - D i q * D p k - D p i * D q k = 0 := by
  simp only [h]
  ring1

/-- A nonzero evaluated minor leaves at least two more directions
beyond the joint tests, which include this evaluation. The final
column needs a relation as well as all the rows. -/
theorem minor_rank_gap [Fintype I] [Module.Finite K V]
    (mul : LinearMap (RingHom.id K) V (LinearMap (RingHom.id K) J U))
    (regular : forall v, Not (v = 0) -> Function.Injective (mul v))
    (j : I -> J) (ind : LinearIndependent K j)
    (M : I -> I -> V) (D : I -> I -> K)
    (x y : I -> K) (minor : forall i k, D i k = x i * y k - y i * x k)
    (p q : I) (pivot : Not (D p q = 0)) (diag : M q q = 0)
    (rows : forall i, Finset.univ.sum (fun k => mul (M i k) (j k)) = 0)
    (col : Finset.univ.sum (fun i => mul (M i q) (j i)) = 0)
    (test : LinearMap (RingHom.id K) V Z) (e : Z) (he : Not (e = 0))
    (eval : forall i k, test (M i k) = HSMul.hSMul (D i k) e) :
    finrank K (LinearMap.range test) + 2 <= finrank K V := by
  let a := fun i k => HSMul.hSMul (D p q) (M i k) -
    HSMul.hSMul (D i q) (M p k) - HSMul.hSMul (D p i) (M q k)
  have vanish (i k : I) : test (a i k) = 0 := by
    simp only [a, map_sub, map_smul, eval, smul_smul, <- sub_smul,
      minor_pivot x y D minor, zero_smul]
  have rel (i : I) : Finset.univ.sum (fun k => mul (a i k) (j k)) = 0 := by
    simp only [a, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Finset.sum_sub_distrib, <- Finset.smul_sum, rows, smul_zero, sub_zero]
  by_contra small
  have zero (i : I) : a i = 0 := by
    by_contra nz
    exact small (jet_rank_gap mul regular j ind _ (rel i) test (vanish i) nz)
  let v := fun i => HSMul.hSMul (D p q) (M i q)
  have hcol : Finset.univ.sum (fun i => mul (v i) (j i)) = 0 := by
    simp only [v, map_smul, LinearMap.smul_apply, <- Finset.smul_sum, col, smul_zero]
  have proportional (i : I) : HSMul.hSMul (D i q) (M p q) = v i := by
    have h := congrFun (zero i) q
    simp only [a, diag, smul_zero, sub_zero, Pi.zero_apply, sub_eq_zero] at h
    exact h.symm
  have bad := congrFun (proportional_zero mul regular j ind v hcol (M p q)
    (fun i => D i q) proportional) p
  change HSMul.hSMul (D p q) (M p q) = 0 at bad
  have h := eval p q
  rw [(smul_eq_zero.mp bad).resolve_left pivot, map_zero] at h
  exact he ((smul_eq_zero.mp h.symm).resolve_left pivot)

variable {A B D : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup D] [Module K D]

/-- Evaluate common row combinations, keeping a single test map for
every entry. If at most one coefficient direction remains untested,
the measured values determine the entire rows. The bound can use
any upper space for the simultaneous measurements. -/
theorem row_dimension [Fintype I] [Module.Finite K V]
    [Module.Finite K A] [Module.Finite K B]
    (mul : LinearMap (RingHom.id K) V (LinearMap (RingHom.id K) J U))
    (regular : forall v, Not (v = 0) -> Function.Injective (mul v))
    (j : I -> J) (ind : LinearIndependent K j)
    (r : LinearMap (RingHom.id K) A (I -> V))
    (rel : forall a, Finset.univ.sum (fun k => mul (r a k) (j k)) = 0)
    (test : LinearMap (RingHom.id K) V Z)
    (enough : finrank K V <= finrank K (LinearMap.range test) + 1)
    (m : LinearMap (RingHom.id K) A B)
    (read : forall a, m a = 0 -> forall k, test (r a k) = 0)
    (S : Submodule K B) (mem : forall a, Membership.mem S (m a)) :
    finrank K (LinearMap.range r) <= finrank K S := by
  apply observation_bound m r S mem
  intro a ha
  by_contra nz
  have gap := jet_rank_gap mul regular j ind (r a) (rel a) test (read a ha) nz
  omega

/-- For two families of products with a common value, it suffices to
check that every equality forces the first argument onto the chosen
line and that the second multiplication is injective. -/
theorem product_dimension [Module.Finite K A] [Module.Finite K B] [Module.Finite K D]
    (f : LinearMap (RingHom.id K) A D) (g : LinearMap (RingHom.id K) B D)
    (u : A) (v : B) (common : f u = g v) (inj : Function.Injective g)
    (overlap : forall a b, f a = g b -> exists c : K, HSMul.hSMul c u = a) :
    finrank K A + finrank K B <= finrank K D + 1 := by
  let h := f.coprod g
  have hz : h (u, -v) = 0 := by
    simp only [h, LinearMap.coprod_apply, map_neg, common, add_neg_cancel]
  let w : LinearMap.ker h := Subtype.mk (u, -v) (LinearMap.mem_ker.mpr hz)
  have small : finrank K (LinearMap.ker h) <= 1 := by
    refine finrank_le_one_iff.mpr (Exists.intro w fun t => ?_)
    have eq : f t.val.1 = g (-t.val.2) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp t.property)
    refine (overlap _ _ eq).elim fun c hc => Exists.intro c ?_
    have hg : HSMul.hSMul c v = -t.val.2 := by
      apply inj
      rw [map_smul, <- common, <- map_smul, hc, eq]
    apply Subtype.ext
    apply Prod.ext
    next => exact hc
    next =>
      change HSMul.hSMul c (-v) = t.val.2
      rw [smul_neg, hg, neg_neg]
  have upper := Submodule.finrank_le (LinearMap.range h)
  have dim := h.finrank_range_add_finrank_ker
  rw [finrank_prod] at dim
  omega

end ContactRelations
