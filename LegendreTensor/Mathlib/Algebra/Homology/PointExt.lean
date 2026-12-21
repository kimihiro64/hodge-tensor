/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Homology.RegularPairExt
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AdjoinRoot

/-!
# Point modules on the plane

Compare the polynomial traces and degree-two self-extensions of
finite sums of copies of K[t,s]/(s,t^k). Both measurements use
the same action of K[t,s]. All dimensions are taken over K.
-/

set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Abelian
universe u
namespace ModuleCat

variable {K : Type u} [Field K]

private theorem cc_C {A : Type u} [CommRing A] (a : A) :
    constantCoeff (C a) = a := coeff_C_zero

private theorem cc_X {A : Type u} [CommRing A] :
    constantCoeff (X : Polynomial A) = 0 := coeff_X_zero

/-- Set the outer coordinate to zero and reduce the inner one modulo q. -/
@[instance_reducible]
def planeQuotient (q : Polynomial K) :
    Algebra (Polynomial (Polynomial K)) (AdjoinRoot q) :=
  ((AdjoinRoot.mk q).comp constantCoeff).toAlgebra

attribute [local instance] planeQuotient

private theorem plane_apply (q : Polynomial K) (a : Polynomial (Polynomial K)) :
    algebraMap (Polynomial (Polynomial K)) (AdjoinRoot q) a =
      AdjoinRoot.mk q (constantCoeff a) := rfl

theorem planeTower (q : Polynomial K) :
    IsScalarTower K (Polynomial (Polynomial K)) (AdjoinRoot q) := by
  apply IsScalarTower.of_algebraMap_eq
  intro c
  rw [plane_apply, Polynomial.algebraMap_apply, cc_C]
  rfl

attribute [local instance] planeTower

private theorem plane_onto (q : Polynomial K) :
    Function.Surjective (algebraMap (Polynomial (Polynomial K)) (AdjoinRoot q)) :=
  AdjoinRoot.mk_surjective.comp constantCoeff_surjective

private theorem plane_exact (q : Polynomial K) :
    Function.Exact (pairRow (Polynomial (Polynomial K)) X (C q))
      (Algebra.linearMap (Polynomial (Polynomial K)) (AdjoinRoot q)) := by
  intro a
  change AdjoinRoot.mk q (constantCoeff a) = 0 <-> _
  rw [AdjoinRoot.mk_eq_zero]
  constructor
  next =>
    intro h
    refine Exists.elim h (fun v hv => ?_)
    have d : Dvd.dvd X (a - C q * C v) := by
      apply X_dvd_iff.mpr
      change constantCoeff (a - C q * C v) = 0
      rw [map_sub, map_mul, cc_C, cc_C, hv, sub_self]
    refine Exists.elim d (fun u hu => ?_)
    refine Exists.intro (u, C v) ?_
    change X * u + C q * C v = a
    rw [<- hu, sub_add_cancel]
  next =>
    intro h
    refine Exists.elim h (fun v hv => ?_)
    change X * v.1 + C q * v.2 = a at hv
    rw [<- hv, map_add, map_mul, map_mul, cc_X, cc_C, zero_mul, zero_add]
    exact dvd_mul_right _ _

private theorem plane_regular (q : Polynomial K) (hq : Not (q = 0))
    (v w : Polynomial (Polynomial K)) (h : C q * v = X * w) : Dvd.dvd X v := by
  have eq := congrArg constantCoeff h
  rw [map_mul, map_mul, cc_C, cc_X, zero_mul] at eq
  exact X_dvd_iff.mpr ((mul_eq_zero.mp eq).resolve_left hq)

variable (K) (k m : Nat)

/-- Dimension of the actual second Ext group for m copies of a
length-k curvilinear point module, restricted to the ground field. -/
def pointExtDim : Nat :=
  Module.finrank K (RestrictScalars K (Polynomial (Polynomial K))
    (Ext.{u}
      (of (Polynomial (Polynomial K)) (Fin m -> AdjoinRoot ((X : Polynomial K) ^ k)))
      (of (Polynomial (Polynomial K)) (Fin m -> AdjoinRoot ((X : Polynomial K) ^ k))) 2))

private theorem point_length :
    Module.finrank K (AdjoinRoot ((X : Polynomial K) ^ k)) = k := by
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' (monic_X_pow k)),
    Fintype.card_fin, natDegree_X_pow]

theorem pointExtDim_eq : pointExtDim K k m = m * m * k := by
  have inj : Function.Injective
      (fun a : Polynomial (Polynomial K) => X * a) :=
    fun _ _ h => sub_eq_zero.mp
      ((mul_eq_zero.mp ((mul_sub X _ _).trans (sub_eq_zero.mpr h))).resolve_left X_ne_zero)
  unfold pointExtDim
  rw [regularPairExt_finrank X (C (X ^ k)) (Fin m) K inj
      (plane_regular _ (pow_ne_zero k X_ne_zero)) (plane_exact _) (plane_onto _),
    Fintype.card_fin, point_length]

/-- The action underlying the self-extension computation. -/
def pointAction : AlgHom K (Polynomial (Polynomial K))
    (Module.End K (Fin m -> AdjoinRoot ((X : Polynomial K) ^ k))) :=
  Algebra.lsmul K K _

theorem pointAction_apply (a : Polynomial (Polynomial K))
    (v : Fin m -> AdjoinRoot ((X : Polynomial K) ^ k)) (i : Fin m) :
    pointAction K k m a v i = AdjoinRoot.mk (X ^ k) (constantCoeff a) * v i := rfl

theorem pointModule_finrank :
    Module.finrank K (Fin m -> AdjoinRoot ((X : Polynomial K) ^ k)) = m * k := by
  let : Module.Finite K (AdjoinRoot ((X : Polynomial K) ^ k)) :=
    (monic_X_pow k).finite_adjoinRoot
  rw [Module.finrank_pi_fintype]
  simp [point_length]

theorem pointTrace (a : Polynomial (Polynomial K)) :
    LinearMap.trace K _ (pointAction K k m a) =
      constantCoeff (constantCoeff a) * ((m * k : Nat) : K) := by
  let S := AdjoinRoot ((X : Polynomial K) ^ k)
  let V := Fin m -> S
  let : Module.Finite K S := (monic_X_pow k).finite_adjoinRoot
  let c := constantCoeff (constantCoeff a)
  let b := constantCoeff a
  have d : Dvd.dvd X (b - C c) := by
    apply X_dvd_iff.mpr
    change constantCoeff (b - C c) = 0
    rw [map_sub, cc_C]
    exact sub_self _
  have nil : IsNilpotent (AdjoinRoot.mk (X ^ k) (b - C c)) := by
    refine Exists.intro k ?_
    rw [<- map_pow, AdjoinRoot.mk_eq_zero]
    exact pow_dvd_pow_of_dvd d k
  let l : AlgHom K S (Module.End K V) := Algebra.lsmul K K V
  have h : l (AdjoinRoot.mk (X ^ k) (b - C c)) =
      pointAction K k m a - HSMul.hSMul c (1 : Module.End K V) := by
    rw [map_sub, map_sub]
    apply congrArg (fun e : Module.End K V => pointAction K k m a - e)
    rw [AdjoinRoot.mk_C, <- AdjoinRoot.algebraMap_eq, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]
  have zero := isNilpotent_iff_eq_zero.mp
    (LinearMap.isNilpotent_trace_of_isNilpotent (nil.map l))
  rw [h, map_sub, map_smul, LinearMap.trace_one] at zero
  rw [sub_eq_zero.mp zero, smul_eq_mul]
  rw [show Module.finrank K V = m * k from pointModule_finrank K k m]

theorem pointPower_zero_iff (hm : 0 < m) (j : Nat) :
    pointAction K k m (C (X ^ j)) = 0 <-> k <= j := by
  constructor
  next =>
    intro h
    let i := Fin.mk 0 hm
    have z := DFunLike.congr_fun h
      (fun _ => (1 : AdjoinRoot ((X : Polynomial K) ^ k)))
    have h0 := congrFun z i
    rw [pointAction_apply, cc_C, mul_one, LinearMap.zero_apply, Pi.zero_apply,
      AdjoinRoot.mk_eq_zero] at h0
    have hd := Polynomial.natDegree_le_of_dvd h0 (pow_ne_zero j X_ne_zero)
    rwa [natDegree_X_pow, natDegree_X_pow] at hd
  next =>
    intro h
    apply LinearMap.ext
    intro v
    funext i
    have e : AdjoinRoot.mk ((X : Polynomial K) ^ k) (X ^ j) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr (pow_dvd_pow X h)
    rw [pointAction_apply, cc_C, e, zero_mul, LinearMap.zero_apply, Pi.zero_apply]

/-- At fixed positive length, a bound on Ext is equivalent to retention
of the indicated coordinate powers in the action. -/
theorem pointBudget_iff (d b : Nat) (len : m * k = d) (hd : 0 < d) :
    pointExtDim K k m <= b * d <->
      forall j : Nat, pointAction K k m (C (X ^ j)) = 0 -> d <= b * j := by
  have both : 0 < m * k := by rw [len]; exact hd
  have hm : 0 < m := Nat.pos_of_mul_pos_right both
  have hk : 0 < k := Nat.pos_of_mul_pos_left both
  rw [pointExtDim_eq, Nat.mul_assoc, len]
  constructor
  next =>
    intro h j hj
    have le := Nat.le_of_mul_le_mul_right h hd
    exact len.ge.trans (Nat.mul_le_mul le ((pointPower_zero_iff K k m hm j).mp hj))
  next =>
    intro h
    have eq := h k ((pointPower_zero_iff K k m hm k).mpr le_rfl)
    exact Nat.mul_le_mul_right d (Nat.le_of_mul_le_mul_right (len.le.trans eq) hk)

/-- One operator test decides the budget. -/
theorem pointBudget_test (d b : Nat) (len : m * k = d) (hd : 0 < d) (hb : 0 < b) :
    pointExtDim K k m <= b * d <->
      Not (pointAction K k m (C (X ^ ((d - 1) / b))) = 0) := by
  have both : 0 < m * k := by rw [len]; exact hd
  have hm := Nat.pos_of_mul_pos_right both
  rw [pointBudget_iff K k m d b len hd, pointPower_zero_iff K k m hm,
    Nat.le_div_iff_mul_le hb, Nat.mul_comm k b]
  constructor
  next =>
    intro h
    have e := h k ((pointPower_zero_iff K k m hm k).mpr le_rfl)
    omega
  next =>
    intro h j hj
    have e : d <= b * k := by omega
    exact e.trans (Nat.mul_le_mul_left b ((pointPower_zero_iff K k m hm j).mp hj))

/-- Every word of polynomial actions, including the empty word. -/
theorem pointWordTrace (w : List (Polynomial (Polynomial K))) :
    LinearMap.trace K _ (w.map (pointAction K k m)).prod =
      constantCoeff (constantCoeff w.prod) * ((m * k : Nat) : K) := by
  rw [<- map_list_prod, pointTrace]

/-- Even the complete family of word traces at fixed length allows
different second Ext dimensions. -/
theorem pointTrace_comparison (d : Nat) (hd : 1 < d) :
    Module.finrank K (Fin 1 -> AdjoinRoot ((X : Polynomial K) ^ d)) =
      Module.finrank K (Fin d -> AdjoinRoot ((X : Polynomial K) ^ 1)) /\
    (forall w : List (Polynomial (Polynomial K)),
      LinearMap.trace K _ (w.map (pointAction K d 1)).prod =
        LinearMap.trace K _ (w.map (pointAction K 1 d)).prod) /\
    pointExtDim K d 1 = d /\ pointExtDim K 1 d = d * d /\
    pointExtDim K d 1 < pointExtDim K 1 d := by
  rw [pointModule_finrank, pointModule_finrank, pointExtDim_eq, pointExtDim_eq,
    one_mul, one_mul, one_mul, mul_one, mul_one]
  refine And.intro rfl (And.intro ?_ (And.intro rfl (And.intro rfl ?_)))
  next =>
    intro w
    rw [pointWordTrace, pointWordTrace, one_mul, mul_one]
  next =>
    simpa only [one_mul] using
      Nat.mul_lt_mul_of_pos_right hd (Nat.lt_trans Nat.zero_lt_one hd)

/-- For a positive length and a positive multiplier, an arbitrary
predicate of all word traces can decide this bound on the whole
family exactly when the bound already holds for every member. -/
theorem pointTrace_budget_iff (d b : Nat) (hd : 0 < d) (hb : 0 < b) :
    (Exists fun test : (List (Polynomial (Polynomial K)) -> K) -> Prop =>
      forall i n : Nat, n * i = d ->
        (test (fun w => LinearMap.trace K _ (w.map (pointAction K i n)).prod) <->
          pointExtDim K i n <= b * d)) <-> d <= b := by
  constructor
  next =>
    intro h
    by_contra bad
    have lt := Nat.lt_of_not_ge bad
    have cmp := pointTrace_comparison K d (Nat.lt_of_le_of_lt hb lt)
    refine Exists.elim h (fun test ht => ?_)
    have first := (ht d 1 (one_mul d)).mpr
      (cmp.2.2.1.le.trans (Nat.le_mul_of_pos_left d hb))
    rw [funext cmp.2.1] at first
    have second := (ht 1 d (mul_one d)).mp first
    rw [cmp.2.2.2.1] at second
    exact bad (Nat.le_of_mul_le_mul_right second hd)
  next =>
    intro le
    refine Exists.intro (fun _ => True) ?_
    intro i n len
    rw [true_iff, pointBudget_test K i n d b len hd hb]
    have both : 0 < n * i := by rw [len]; exact hd
    have e : (d - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
    rw [e, pointPower_zero_iff K i n (Nat.pos_of_mul_pos_right both)]
    exact Nat.not_le.mpr (Nat.pos_of_mul_pos_left both)

end ModuleCat
end
