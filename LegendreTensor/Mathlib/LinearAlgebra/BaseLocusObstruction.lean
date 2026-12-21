/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.DeterminantDescent
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Bounding principal parts by two restriction defects

Suppose a section is determined by its principal parts on a finite
scheme, and these parts annihilate the sections restricted from an
ambient space. Enlarge the finite scheme before estimating the rank
of the defect of restriction. Two consecutive exact pairs then
bound the number of such sections.

The numerical results give a uniform range for the two vanishing
tests in terms of a polarization, a row count and a twist.
-/

set_option autoImplicit false
open Module

namespace BaseLocusObstruction

variable {K X Y A B C P T : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup P] [Module K P]
    [AddCommGroup T] [Module K T]

/-- Sections detected on the smaller scheme give independent
functionals on the defect of restriction to the larger scheme. -/
theorem principal_bound [Module.Finite K Y]
    (ev : LinearMap (RingHom.id K) X Y) (delta : LinearMap (RingHom.id K) Y B)
    (row : Function.Exact ev delta)
    (res : LinearMap (RingHom.id K) Y T) (onto : Function.Surjective res)
    (parts : LinearMap (RingHom.id K) P (Module.Dual K T))
    (inj : Function.Injective parts)
    (zero : forall p x, parts p (res (ev x)) = 0) :
    finrank K P <= finrank K delta.range := by
  let h := res.dualMap.comp parts
  have hi : Function.Injective h :=
    (LinearMap.dualMap_injective_iff.mpr onto).comp inj
  have le : h.range <= delta.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.exact_iff.mp row]
    intro d hd
    refine (LinearMap.mem_range.mp hd).elim fun p hp => ?_
    rw [<- hp]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro y hy
    refine (LinearMap.mem_range.mp hy).elim fun x hx => ?_
    rw [<- hx]
    exact zero p x
  rw [<- LinearMap.finrank_range_of_inj hi, <- delta.finrank_range_dualMap_eq_finrank_range]
  exact Submodule.finrank_mono le

/-- The two ambient cohomology dimensions pay for all principal
parts simultaneously, with no independence required of the two maps. -/
theorem two_term_bound [Module.Finite K Y] [Module.Finite K A]
    [Module.Finite K B] [Module.Finite K C]
    (ev : LinearMap (RingHom.id K) X Y) (delta : LinearMap (RingHom.id K) Y B)
    (row : Function.Exact ev delta)
    (left : LinearMap (RingHom.id K) (Prod A A) B)
    (right : LinearMap (RingHom.id K) B C)
    (pair : Function.Exact left right)
    (res : LinearMap (RingHom.id K) Y T) (onto : Function.Surjective res)
    (parts : LinearMap (RingHom.id K) P (Module.Dual K T))
    (inj : Function.Injective parts)
    (zero : forall p x, parts p (res (ev x)) = 0) :
    finrank K P <= 2 * finrank K A + finrank K C := by
  have h := principal_bound ev delta row res onto parts inj zero
  have middle := right.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp pair] at middle
  have l := left.finrank_range_le
  rw [finrank_prod] at l
  have r := right.range.finrank_le
  have small := delta.range.finrank_le
  omega

/-- A nonzero obstruction requires one of two losses. The first
can come from a component of multiplicity c and positive polarization
degree t. Keep both its contribution and its cost in the fixed part. -/
theorem scale (n q r m a b : Nat) (hq : 0 < q)
    (positive : 0 < 2 * a + b)
    (first : 0 < a -> exists c t : Nat, 0 < t /\ c * t <= r * m * q /\
      n * t <= r * m * t + 2 * c)
    (second : 0 < b -> n <= 2 * r * m) :
    n <= r * m * (1 + 2 * q) := by
  by_cases h : 0 < a
  next =>
    refine (first h).elim fun c hc => hc.elim fun t ht => ?_
    have small := (Nat.le_mul_of_pos_right c ht.1).trans ht.2.1
    have large := small.trans (Nat.le_mul_of_pos_right (r * m * q) ht.1)
    apply Nat.le_of_mul_le_mul_right _ ht.1
    calc
      _ <= r * m * t + 2 * c := ht.2.2
      _ <= r * m * t + 2 * (r * m * q * t) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ large) _
      _ = _ := by ring
  next =>
    have size := second (by omega)
    rw [mul_assoc, mul_comm 2] at size
    exact size.trans (Nat.mul_le_mul_left _ (by omega))

/-- Keep the dimension obstruction and the determinant degree
obstruction together for the same lift. -/
theorem joint_cost (n q r m d s u e a b : Nat) (hq : 0 < q)
    (positive : 0 < 2 * a + b)
    (first : 0 < a -> exists c t : Nat, 0 < t /\ c * t <= r * m * q /\
      n * t <= r * m * t + 2 * c)
    (second : 0 < b -> n <= 2 * r * m)
    (size : 2 * r * m <= n) (moving : u <= r * m * q)
    (compare : n * u <= r * d + e) (base : e * q <= u * u) (read : n * s <= e) :
    n <= r * m * (1 + 2 * q) /\ n ^ 3 * s * q <= (2 * r * d) ^ 2 :=
  And.intro (scale n q r m a b hq positive first second)
    (DeterminantDescent.cost_of_lift n q r d s u e m hq size moving compare base read)

/-- Largest integral twist strictly below the obstruction scale
for all ranks up to eight. -/
def twist (n q : Nat) : Nat := (n - 1) / (8 * (1 + 2 * q))

/-- If a low degree provides the two obstruction estimates for the
indicated twist, the degree must reach the quadratic threshold.
The lower limit on n ensures the twist is positive. -/
theorem quadratic_threshold (n q d : Nat) (hq : 0 < q) (hn : 8 * (1 + 2 * q) < n)
    (lift : forall m : Nat, 0 < m -> m < n -> 2 * d < 4 + m ^ 2 * q ->
      exists r a b : Nat, r <= 8 /\ 0 < 2 * a + b /\
        (0 < a -> exists c t : Nat, 0 < t /\ c * t <= r * m * q /\
          n * t <= r * m * t + 2 * c) /\ (0 < b -> n <= 2 * r * m)) :
    4 + twist n q ^ 2 * q <= 2 * d := by
  let m := twist n q
  have pos : 0 < m := Nat.div_pos (by omega) (by omega)
  have cap : m * (8 * (1 + 2 * q)) <= n - 1 := Nat.div_mul_le_self _ _
  have lt : m < n := by
    have low := Nat.le_mul_of_pos_right m (show 0 < 8 * (1 + 2 * q) by omega)
    omega
  apply le_of_not_gt
  intro small
  refine (lift m pos lt small).elim fun r hr => hr.elim fun a ha => ha.elim fun b hb => ?_
  have bound := scale n q r m a b hq hb.2.1 hb.2.2.1 hb.2.2.2
  have impossible : n <= n - 1 := by
    calc
      _ <= r * m * (1 + 2 * q) := bound
      _ <= 8 * m * (1 + 2 * q) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb.1)
      _ = m * (8 * (1 + 2 * q)) := by ring
      _ <= n - 1 := cap
  exact (Nat.not_le_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt hn) (show 0 < 1 by decide))) impossible

section Sections

variable {I G E F S W : Type*} [Finite I] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup S] [Module K S]
    [AddCommGroup W] [Module K W]

/-- Suppose the generating sections which vanish at a point have
zero readings. Independent readings of sections through this point
then require independent classes in the boundary space. -/
theorem independent_boundaries (generate : LinearMap (RingHom.id K) E S)
    (atPoint : LinearMap (RingHom.id K) S F) (col : G -> E)
    (boundary : LinearMap (RingHom.id K) S W) (read : LinearMap (RingHom.id K) S X)
    (localRow : Function.Exact col (atPoint.comp generate))
    (globalRow : Function.Exact generate boundary)
    (zero : forall g, read (generate (col g)) = 0)
    (z : I -> S) (through : forall i, atPoint (z i) = 0)
    (ind : LinearIndependent K (fun i => read (z i))) :
    LinearIndependent K (fun i => boundary (z i)) := by
  let _ := Fintype.ofFinite I
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let y := Finset.univ.sum fun i => HSMul.hSMul (c i) (z i)
  have graph : atPoint y = 0 := by
    simp only [y, map_sum, map_smul, through, smul_zero, Finset.sum_const_zero]
  have ker : boundary y = 0 := by simpa only [y, map_sum, map_smul] using hc
  have invisible : read y = 0 := by
    refine ((globalRow y).mp ker).elim fun e he => ?_
    have h : atPoint.comp generate e = 0 := by rw [LinearMap.comp_apply, he, graph]
    refine ((localRow e).mp h).elim fun g hg => ?_
    rw [<- he, <- hg, zero]
  apply Fintype.linearIndependent_iff.mp ind c
  simpa only [y, map_sum, map_smul] using invisible

/-- The inputs through the point form a single generated line.
An alternating reading against its generator kills that line. -/
theorem line_invisible (generate : LinearMap (RingHom.id K) E S)
    (atPoint : LinearMap (RingHom.id K) S F)
    (boundary : LinearMap (RingHom.id K) S W) (read : LinearMap (RingHom.id K) S X)
    (e : E) (localRow : Function.Exact (fun c : K => HSMul.hSMul c e)
      (atPoint.comp generate)) (globalRow : Function.Exact generate boundary)
    (zero : read (generate e) = 0)
    (z : S) (through : atPoint z = 0) (boundZero : boundary z = 0) :
    read z = 0 := by
  refine ((globalRow z).mp boundZero).elim fun v hv => ?_
  have h : atPoint.comp generate v = 0 := by rw [LinearMap.comp_apply, hv, through]
  refine ((localRow v).mp h).elim fun c hc => ?_
  rw [<- hv, <- hc, map_smul, map_smul, zero, smul_zero]

end Sections

end BaseLocusObstruction
