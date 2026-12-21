/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.AlternatingPivot
import LegendreTensor.Mathlib.LinearAlgebra.SkewObservation

/-!
# Interpolating alternating observations

Give each output label its own finite block of samples spanning a
common vector space. Any list of target vectors can be recovered by
pairing an array of two-row minors with residuals on these samples.

The planes are fixed before the targets are given. Two labels carry
all residuals. A third provides a nonzero relation at each sample,
annihilating every column of the same minor array. The construction
uses no division or genericity hypothesis on the field.

A lift of the residuals through a shared linear readout has a
different constraint. Column relations in the space before readout
force the observations to vanish. For the prescribed planes this
can be detected at each individual sample.
-/

set_option autoImplicit false
open AlternatingPivot

namespace AlternatingInterpolation

variable {K I J V : Type*} [Field K] [Fintype I] [Fintype J]
    [AddCommGroup V] [Module K V]

/-- Sum products of scalar entries against the given sample vectors. -/
def pairing (e : J -> I -> V) :
    LinearMap (RingHom.id K) (J -> I -> K)
      (LinearMap (RingHom.id K) (J -> I -> K) V) where
  toFun a :=
    { toFun := fun b => Finset.univ.sum fun j =>
        Finset.univ.sum fun i => HSMul.hSMul (a j i * b j i) (e j i)
      map_add' := by
        intro b c
        simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro k b
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
          mul_smul, smul_comm (a _ _) k] }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro k a
    apply LinearMap.ext
    intro b
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

variable [DecidableEq J]

/-- Block j contributes to label j and the distinguished label p. -/
def weight (p j l : J) : K :=
  if l = p then 1 else if l = j then 1 else 0

/-- The two coordinates at label l in block j. -/
def column (p q j l : J) : Prod K K :=
  (if l = q then 1 else 0, weight p j l)

omit [Fintype J] in
/-- Every plane has the same invertible pivot. -/
theorem pivot (p q j : J) (pq : Not (p = q)) :
    area (column p q j q) (column p q j p) = (1 : K) := by
  simp [area, column, weight, pq]

omit [Fintype J] in
/-- The relation uses only labels p and r and has coefficient one at r. -/
theorem relation (p q r j : J) (pq : Not (p = q)) (rq : Not (r = q)) :
    (column p q j r : Prod K K) = HSMul.hSMul (weight p j r : K) (column p q j p) := by
  apply Prod.ext
  next => simp [column, pq, rq]
  next =>
    change (weight p j r : K) = (weight p j r : K) * weight p j p
    rw [show (weight p j p : K) = 1 from ite_eq_left rfl, mul_one]

/-- The minor array is constant across the samples in each block. -/
def minor (p q l k j : J) (_ : I) : K :=
  area (column p q j l) (column p q j k)

/-- Use only q and p to realize the first coordinate vector times c. -/
def residual (p q : J) (c : J -> I -> K) (l j : J) (i : I) : K :=
  (if l = q then c j i else 0) - (if l = p then c j i * weight p j q else 0)

omit [Fintype I] in
/-- Contraction retains exactly the weight in the second coordinate. -/
theorem contract (p q : J) (pq : Not (p = q)) (c : J -> I -> K)
    (k j : J) (i : I) :
    Finset.univ.sum (fun l => residual p q c l j i * minor p q l k j i) =
      c j i * weight p j k := by
  simp only [residual, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Fintype.sum_ite_eq']
  simp only [minor, area, column, ite_true, ite_eq_right pq, show (weight p j p : K) = 1 from
    ite_eq_left rfl]
  ring

/-- Sum over labels before summing over samples. -/
theorem observe_eq (p q : J) (pq : Not (p = q)) (e : J -> I -> V)
    (c : J -> I -> K) (k : J) :
    SkewObservation.observe (pairing (K := K) e) (minor p q) (residual p q c) k =
      Finset.univ.sum fun j => HSMul.hSMul (weight p j k : K)
        (Finset.univ.sum fun i => HSMul.hSMul (c j i) (e j i)) := by
  unfold SkewObservation.observe
  change Finset.univ.sum (fun l => Finset.univ.sum fun j =>
    Finset.univ.sum fun i =>
      HSMul.hSMul (residual p q c l j i * minor p q l k j i) (e j i)) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [<- Finset.sum_smul, contract p q pq, mul_comm, mul_smul]

/-- Compensate for the shared label by adjusting just its input. -/
def adjust (p : J) (x : J -> V) (j : J) : V :=
  x j - (if j = p then Finset.univ.sum x - x p else 0)

/-- The fixed planes work for every target. Each block can use
a different spanning family of samples, of any common finite size. -/
theorem realize (p q : J) (pq : Not (p = q)) (e : J -> I -> V)
    (span : forall j, Submodule.span K (Set.range (e j)) = Top.top) (x : J -> V) :
    exists c : J -> I -> K,
      SkewObservation.observe (pairing (K := K) e) (minor p q) (residual p q c) = x := by
  have rep (j : J) : exists a : I -> K,
      Finset.univ.sum (fun i => HSMul.hSMul (a i) (e j i)) = adjust p x j := by
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    rw [span]
    exact Submodule.mem_top
  choose c hc using rep
  refine Exists.intro c (funext fun k => ?_)
  rw [observe_eq p q pq]
  simp only [hc]
  by_cases same : k = p
  next =>
    subst k
    simp [weight, adjust, Finset.sum_sub_distrib]
  next =>
    simp [weight, same, ite_smul, adjust]

section Lift

variable {A : Type*} [AddCommGroup A] [Module K A]

omit [DecidableEq J] in
/-- A common readout at a sample can be postponed until after
contracting the whole column, even for an arbitrary sample array. -/
theorem observe_lift (e : J -> I -> V) (m : J -> J -> J -> I -> K)
    (a : J -> J -> I -> A) (read : J -> I -> LinearMap (RingHom.id K) A K) (k : J) :
    SkewObservation.observe (pairing (K := K) e) m
      (fun l j i => read j i (a l j i)) k =
      Finset.univ.sum fun j => Finset.univ.sum fun i =>
        HSMul.hSMul (read j i (Finset.univ.sum fun l =>
          HSMul.hSMul (m l k j i) (a l j i))) (e j i) := by
  unfold SkewObservation.observe
  change Finset.univ.sum (fun l => Finset.univ.sum fun j =>
    Finset.univ.sum fun i =>
      HSMul.hSMul (read j i (a l j i) * m l k j i) (e j i)) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

omit [DecidableEq J] in
/-- Lifting the residuals through a family satisfying all column
relations would force zero output, regardless of the spanning test. -/
theorem zero_of_lift (e : J -> I -> V) (m : J -> J -> J -> I -> K)
    (a : J -> J -> I -> A) (read : J -> I -> LinearMap (RingHom.id K) A K)
    (b : J -> J -> I -> K) (value : forall l j i, b l j i = read j i (a l j i))
    (kill : forall k j i, Finset.univ.sum (fun l => HSMul.hSMul (m l k j i) (a l j i)) = 0) :
    SkewObservation.observe (pairing (K := K) e) m b = 0 := by
  have eq : b = fun l j i => read j i (a l j i) :=
    funext fun l => funext fun j => funext fun i => value l j i
  funext k
  rw [eq, observe_lift]
  simp only [kill, map_zero, zero_smul, Finset.sum_const_zero, Pi.zero_apply]

omit [Fintype I] in
/-- For the explicit planes one column relation at a single sample
already forces its interpolation coefficient to vanish. -/
theorem coefficient_zero (p q : J) (pq : Not (p = q)) (c : J -> I -> K)
    (j : J) (i : I) (a : J -> A) (read : LinearMap (RingHom.id K) A K)
    (value : forall l, residual p q c l j i = read (a l))
    (kill : Finset.univ.sum (fun l => HSMul.hSMul (minor p q l p j i : K) (a l)) = 0) :
    c j i = 0 := by
  have h := contract p q pq c p j i
  rw [show (weight p j p : K) = 1 from ite_eq_left rfl, mul_one] at h
  rw [<- h, <- map_zero read, <- kill, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [value, map_smul, smul_eq_mul, mul_comm]

end Lift

end AlternatingInterpolation
