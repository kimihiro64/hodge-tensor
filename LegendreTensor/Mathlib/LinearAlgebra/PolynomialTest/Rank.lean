/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank losses of a univariate polynomial family

For distinct nonzero parameters, the positive drops from the rank at
zero sum to at most the degree times that rank. The proof compresses to
the range at zero and injects the kernels into distinct eigenspaces of
one block companion operator. It works over arbitrary fields.
-/

set_option autoImplicit false

open Module

namespace Module.End.PolynomialTest

variable {K V J : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype J] {d : Nat}

/-- Distinct eigenvalues give independent subspaces. -/
theorem sum_finrank_eigen_le [Module.Finite K V] (C : End K V)
    (z : J -> K) (inj : Function.Injective z) :
    (Finset.univ.sum fun j => finrank K (C.eigenspace (z j))) <= finrank K V := by
  classical
  let E := fun j => C.eigenspace (z j)
  have h : iSupIndep E := C.eigenspaces_iSupIndep.comp inj
  have lower := LinearMap.finrank_le_finrank_of_injective h.dfinsupp_lsum_injective
  rw [<- Module.finrank_directSum K (fun j => (E j : Type _))]
  exact lower

/-- Shift the coordinates after applying the leading row. -/
def companion (L : LinearMap (RingHom.id K) (Fin (d + 1) -> V) V) :
    End K (Fin (d + 1) -> V) :=
  LinearMap.pi (Fin.cons L (fun i : Fin d => LinearMap.proj i.castSucc))

/-- Lift a vector by consecutive powers of a scalar. -/
def column (a : K) : LinearMap (RingHom.id K) V (Fin (d + 1) -> V) :=
  LinearMap.pi (fun i => HSMul.hSMul (a ^ i.val) (LinearMap.id : End K V))

/-- The polynomial family with constant coefficient the identity. -/
def test (L : LinearMap (RingHom.id K) (Fin (d + 1) -> V) V) (a : K) : End K V :=
  LinearMap.id - HSMul.hSMul a (L.comp (column a))

/-- A kernel at a nonzero parameter gives an eigenvector at its inverse. -/
theorem column_eigen {L : LinearMap (RingHom.id K) (Fin (d + 1) -> V) V}
    {a : K} (ha : Not (a = 0)) {x : V} (hx : Membership.mem (test L a).ker x) :
    Membership.mem ((companion L).eigenspace (Inv.inv a)) (column a x) := by
  have hi : Inv.inv a * a = 1 := by
    rw [<- one_div, div_mul_cancel_of_imp (fun he => (ha he).elim)]
  have he : x = HSMul.hSMul a (L (column a x)) :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  apply Module.End.mem_eigenspace_iff.mpr
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  next =>
    change L (column a x) = HSMul.hSMul (Inv.inv a) (HSMul.hSMul (a ^ 0) x)
    rw [pow_zero, one_smul]
    have eq := congrArg (fun v => HSMul.hSMul (Inv.inv a) v) he
    rw [<- mul_smul, hi, one_smul] at eq
    exact eq.symm
  next =>
    change HSMul.hSMul (a ^ j.val) x =
      HSMul.hSMul (Inv.inv a) (HSMul.hSMul (a ^ (j.val + 1)) x)
    rw [pow_succ', <- mul_smul, <- mul_assoc, hi, one_mul]

/-- Charge all kernel dimensions to the same companion space. -/
theorem sum_kernel_test_le [Module.Finite K V]
    (L : LinearMap (RingHom.id K) (Fin (d + 1) -> V) V)
    (z : J -> K) (inj : Function.Injective z) (nz : forall j, Not (z j = 0)) :
    (Finset.univ.sum fun j => finrank K (test L (z j)).ker) <=
      (d + 1) * finrank K V := by
  have bound := sum_finrank_eigen_le (companion L) (fun j => Inv.inv (z j))
    (inv_injective.comp inj)
  rw [Module.finrank_pi_fintype] at bound
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at bound
  refine le_trans (Finset.sum_le_sum ?_) bound
  intro j _
  let A := test L (z j)
  let E := (companion L).eigenspace (Inv.inv (z j))
  let inc : LinearMap (RingHom.id K) A.ker E :=
    LinearMap.codRestrict E ((column (z j)).comp A.ker.subtype)
      (fun x => column_eigen (nz j) x.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := inc)
  intro x y he
  apply Subtype.ext
  have e := congrArg (fun w : E => (w.val 0)) he
  change HSMul.hSMul (z j ^ 0) x.val = HSMul.hSMul (z j ^ 0) y.val at e
  simpa using e

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Degree at most d + 1 with unrestricted constant map. -/
def family (A : LinearMap (RingHom.id K) V W)
    (L : LinearMap (RingHom.id K) (Fin (d + 1) -> V) W) (a : K) :
    LinearMap (RingHom.id K) V W :=
  A - HSMul.hSMul a (L.comp (column a))

/-- Total rank loss, truncated at zero separately at each input. -/
theorem sum_rank_drop_le [Module.Finite K V]
    (A : LinearMap (RingHom.id K) V W)
    (L : LinearMap (RingHom.id K) (Fin (d + 1) -> V) W)
    (z : J -> K) (inj : Function.Injective z) (nz : forall j, Not (z j = 0)) :
    (Finset.univ.sum fun j => finrank K A.range - finrank K (family A L (z j)).range) <=
      (d + 1) * finrank K A.range := by
  classical
  refine Exists.elim (A.rangeRestrict.exists_rightInverse_of_surjective
    A.range_rangeRestrict) (fun i hi => ?_)
  refine Exists.elim (A.range.subtype.exists_leftInverse_of_injective
    A.range.ker_subtype) (fun p hp => ?_)
  let lift : LinearMap (RingHom.id K) (Fin (d + 1) -> A.range) (Fin (d + 1) -> V) :=
    LinearMap.pi (fun j => i.comp (LinearMap.proj j))
  let M := p.comp (L.comp lift)
  refine le_trans (Finset.sum_le_sum ?_) (sum_kernel_test_le M z inj nz)
  intro j _
  have proj (x : A.range) : p (A (i x)) = x := by
    have a : A.rangeRestrict (i x) = x := LinearMap.congr_fun hi x
    have b : p x.val = x := LinearMap.congr_fun hp x
    exact (congrArg p (congrArg Subtype.val a)).trans b
  have eq : test M (z j) = p.comp ((family A L (z j)).comp i) := by
    apply LinearMap.ext
    intro x
    have comm : lift (column (z j) x) = column (z j) (i x) := by
      funext k
      change i (HSMul.hSMul (z j ^ k.val) x) = HSMul.hSMul (z j ^ k.val) (i x)
      rw [map_smul]
    change x - HSMul.hSMul (z j) (p (L (lift (column (z j) x)))) =
      p (A (i x) - HSMul.hSMul (z j) (L (column (z j) (i x))))
    rw [comm, map_sub, map_smul, proj]
  have upper : finrank K (test M (z j)).range <= finrank K (family A L (z j)).range := by
    rw [eq, LinearMap.range_comp]
    exact le_trans (Submodule.finrank_map_le p _)
      (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
  have dim := (test M (z j)).finrank_range_add_finrank_ker
  omega

/-- Assemble the nonconstant coefficients into the linear map used in the companion. -/
def coefficientMap (B : Fin (d + 1) -> LinearMap (RingHom.id K) V W) :
    LinearMap (RingHom.id K) (Fin (d + 1) -> V) W :=
  -(Finset.univ.sum fun k => (B k).comp (LinearMap.proj k))

/-- The family permits arbitrary coefficients, including for rectangular maps. -/
theorem family_coefficients (A : LinearMap (RingHom.id K) V W)
    (B : Fin (d + 1) -> LinearMap (RingHom.id K) V W) (a : K) (x : V) :
    family A (coefficientMap B) a x =
      A x + Finset.univ.sum fun i => HSMul.hSMul (a ^ (i.val + 1)) (B i x) := by
  change A x - HSMul.hSMul a (coefficientMap B (column a x)) = _
  simp only [coefficientMap, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, column, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_smul, smul_neg, sub_neg_eq_add, Finset.smul_sum, pow_succ', mul_smul]

/-- If every wrong scalar input loses at least the fraction gap/scale of
the rank at zero, then the degree is at least that fraction times the
number of wrong inputs when scale is positive. The conclusion is cross-multiplied. -/
theorem rank_gap_cost [Module.Finite K V]
    (A : LinearMap (RingHom.id K) V W)
    (L : LinearMap (RingHom.id K) (Fin (d + 1) -> V) W)
    (z : J -> K) (inj : Function.Injective z) (nz : forall j, Not (z j = 0))
    (gap scale : Nat) (hr : 0 < finrank K A.range)
    (loss : forall j, gap * finrank K A.range <=
      scale * (finrank K A.range - finrank K (family A L (z j)).range)) :
    Fintype.card J * gap <= scale * (d + 1) := by
  have bound := sum_rank_drop_le A L z inj nz
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [Nat.mul_assoc, Nat.mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left scale bound)
  rw [Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => loss j)
  simpa using h

end Module.End.PolynomialTest
