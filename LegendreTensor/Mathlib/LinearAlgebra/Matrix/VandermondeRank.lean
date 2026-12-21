/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Rank from a Vandermonde family at distinct orders

Fix a domain over a field with a retraction to that field. If successive
weights have ratios of zero residue, any linear combination of the
weighted power columns has large rank over the ground field. Coefficients
of the combination may belong to the domain itself.
-/

set_option autoImplicit false

noncomputable section

namespace Matrix

open Module

variable {K R I : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable {t : Nat}

/-- Signed row multiplier for an entire block of consecutive labels. -/
def blockWeight (d i : Nat) : Int := (-1 : Int) ^ (d - i) * (d.choose i : Int)

/-- The signed multiplier never removes a row in characteristic zero. -/
theorem blockWeight_ne_zero {d i : Nat} (h : i <= d) :
    Not (blockWeight d i = 0) := by
  unfold blockWeight
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Int.ofNat_ne_zero.mpr (Nat.choose_pos h).ne')

omit [IsDomain R] in
/-- If paired entries have the same product in a block, their weighted
powers cancel up to the order of the block, with any common shift. -/
theorem blockWeight_sum {d j : Nat} (h : j < d) (a z : R) (u v : Nat -> R)
    (same : forall i, i <= d -> u i * v i = z) :
    (Finset.range (d + 1)).sum
      (fun i => ((blockWeight d i : Int) : R) * (a + (i : R)) ^ j * (u i * v i)) = 0 := by
  have e := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := R) h) a
  rw [fwdDiff_iter_eq_sum_shift] at e
  have e' : (Finset.range (d + 1)).sum
      (fun i => ((blockWeight d i : Int) : R) * (a + (i : R)) ^ j) = 0 := by
    simpa only [blockWeight, zsmul_eq_mul, nsmul_eq_mul, mul_one, Pi.zero_apply] using e
  calc
    _ = (Finset.range (d + 1)).sum
        (fun i => ((blockWeight d i : Int) : R) * (a + (i : R)) ^ j * z) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [same i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    _ = 0 := by rw [<- Finset.sum_mul, e', zero_mul]

/-- Evaluate the coefficient vector with increasing exponents. -/
def powerValue (b : Fin t -> R) (x : R) : R :=
  Finset.univ.sum (fun j => b j * x ^ j.val)

omit [IsDomain R] in
private theorem least_divisor (tot : forall a b : R, Dvd.dvd a b \/ Dvd.dvd b a)
    (b : I -> R) (s : Finset I) (hs : s.Nonempty) :
    exists i, Membership.mem s i /\ forall j, Membership.mem s j -> Dvd.dvd (b i) (b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim ((Finset.not_nonempty_empty) hs)
  | @insert a s _ ih =>
    by_cases h : s.Nonempty
    next =>
      refine (ih h).elim fun i hi => ?_
      rcases tot (b a) (b i) with ha | ha
      next =>
        refine Exists.intro a (And.intro (Finset.mem_insert_self a s) ?_)
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        next => exact dvd_refl _
        next => exact dvd_trans ha (hi.2 j hj)
      next =>
        refine Exists.intro i (And.intro (Finset.mem_insert_of_mem hi.1) ?_)
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        next => exact ha
        next => exact hi.2 j hj
    next =>
      rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact Exists.intro a (by simp)

private theorem primitive_coefficients (tot : forall a b : R, Dvd.dvd a b \/ Dvd.dvd b a)
    (rho : AlgHom K R K) (b : Fin t -> R) (h : Not (b = 0)) :
    exists d : R, exists c : Fin t -> R, Not (d = 0) /\ Not (Function.comp rho c = 0) /\
      forall j, b j = d * c j := by
  have hn : (Finset.univ : Finset (Fin t)).Nonempty := by
    by_contra he
    apply h
    funext i
    exact False.elim (he (Exists.intro i (Finset.mem_univ i)))
  refine (least_divisor tot b _ hn).elim fun i hi => ?_
  have hd : Not (b i = 0) := by
    intro h0
    apply h
    funext j
    have e := hi.2 j (Finset.mem_univ j)
    rw [h0] at e
    exact zero_dvd_iff.mp e
  have hh : forall j, exists x, b j = b i * x := fun j => hi.2 j (Finset.mem_univ j)
  choose c hc using hh
  refine Exists.intro (b i) (Exists.intro c (And.intro hd (And.intro ?_ hc)))
  have h1 : c i = 1 := by
    have e : b i * c i = b i * 1 := (hc i).symm.trans (mul_one _).symm
    rw [<- sub_eq_zero, <- mul_sub] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hd)
  intro he
  have e : rho (c i) = 0 := congrFun he i
  rw [h1, map_one] at e
  exact one_ne_zero e

omit [IsDomain R] in
private theorem residue_count (rho : AlgHom K R K) (x : I -> R)
    (hx : Function.Injective (Function.comp rho x))
    (b : Fin t -> R) (hb : Not (Function.comp rho b = 0))
    (s : Finset I) (hs : forall i, Membership.mem s i -> rho (powerValue b (x i)) = 0) :
    s.card < t := by
  by_contra h
  have hc : Fintype.card (Fin t) <= Fintype.card s := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact le_of_not_gt h
  refine (Function.Embedding.nonempty_of_card_le hc).elim fun e => ?_
  apply hb
  apply eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (hx.comp (Subtype.val_injective.comp e.injective))
  intro i
  have he := hs (e i).val (e i).property
  simpa only [powerValue, map_sum, map_mul, map_pow, Function.comp_apply] using he

variable [Fintype I] [LinearOrder I]

/-- Distinct orders remain independent after multiplying the elements by
factors of nonzero residue. No discreteness of the orders is required. -/
theorem linearIndependent_of_ordered_ratios (rho : AlgHom K R K) (v u : I -> R)
    (hv : forall i, Not (v i = 0)) (hu : forall i, Not (rho (u i) = 0))
    (order : forall i j, i < j -> exists r : R, v j = v i * r /\ rho r = 0) :
    LinearIndependent K (fun i => v i * u i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  let s := Finset.univ.filter (fun j => Not (c j = 0))
  have hs : s.Nonempty := Exists.intro i (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hi))
  let a := s.min' hs
  have ha : Membership.mem s a := Finset.min'_mem _ _
  have H : forall j, exists r : R, Membership.mem s j ->
      v j = v a * r /\ rho r = if j = a then 1 else 0 := by
    intro j
    by_cases h : Membership.mem s j
    next =>
      rcases (Finset.min'_le s j h).eq_or_lt with hj | hj
      next =>
        change a = j at hj
        rw [<- hj]
        exact Exists.intro 1 (by simp)
      next =>
        refine (order a j hj).elim fun r hr => Exists.intro r (fun _ => ?_)
        exact And.intro hr.1 (hr.2.trans (ite_eq_right (ne_of_gt hj)).symm)
    next => exact Exists.intro 0 fun h' => False.elim (h h')
  choose r hr using H
  have e : v a * s.sum (fun j => HSMul.hSMul (c j) (r j * u j)) = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ hc
    let f := fun j => HSMul.hSMul (c j) (v j * u j)
    refine Eq.trans (b := s.sum f) (Finset.sum_congr rfl ?_) ?_
    next =>
      intro j hj
      unfold f
      rw [Algebra.smul_def, mul_left_comm, <- mul_assoc (v a) (r j), <- (hr j hj).1,
        <- Algebra.smul_def]
    next =>
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hz : c j = 0 := by
        by_contra hn
        exact hj (Finset.mem_filter.mpr (And.intro (Finset.mem_univ j) hn))
      rw [hz, zero_smul]
  have h0 := (mul_eq_zero.mp e).resolve_left (hv a)
  have hz := congrArg rho h0
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem a ha] at hz
  next =>
    rw [map_smul, map_mul, (hr a ha).2, ite_eq_left rfl, one_mul, smul_eq_mul] at hz
    exact (hu a) ((mul_eq_zero.mp hz).resolve_left (Finset.mem_filter.mp ha).2)
  next =>
    intro j hj ne
    rw [map_smul, map_mul, (hr j hj).2, ite_eq_right ne, zero_mul, smul_zero]

/-- For a nonzero coefficient vector the weighted power evaluations
contain more than card I minus t independent values over the ground
field. The coefficients need not come from the ground field. -/
theorem independent_power_subset
    (tot : forall a b : R, Dvd.dvd a b \/ Dvd.dvd b a)
    (rho : AlgHom K R K) (v x : I -> R)
    (hv : forall i, Not (v i = 0))
    (order : forall i j, i < j -> exists r : R, v j = v i * r /\ rho r = 0)
    (hx : Function.Injective (Function.comp rho x))
    (b : Fin t -> R) (hb : Not (b = 0)) :
    exists s : Finset I, Fintype.card I < s.card + t /\
      LinearIndependent K (fun i : s => v i.val * powerValue b (x i.val)) := by
  classical
  refine (primitive_coefficients tot rho b hb).elim fun d h => ?_
  refine h.elim fun c hc => ?_
  let bad := Finset.univ.filter fun i => rho (powerValue c (x i)) = 0
  let s := Finset.univ \ bad
  have small : bad.card < t :=
    residue_count rho x hx c hc.2.1 bad fun _ hi => (Finset.mem_filter.mp hi).2
  refine Exists.intro s (And.intro ?_ ?_)
  next =>
    have card : s.card + bad.card = Fintype.card I :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
    exact card.symm.trans_lt (Nat.add_lt_add_left small _)
  next =>
    let w := fun i : s => v i.val * d
    let u := fun i : s => powerValue c (x i.val)
    have eq : (fun i : s => v i.val * powerValue b (x i.val)) =
        fun i => w i * u i := by
      funext i
      simp only [w, u, powerValue, hc.2.2, mul_assoc, Finset.mul_sum]
    rw [eq]
    apply linearIndependent_of_ordered_ratios rho w u
    next => exact fun i => mul_ne_zero (hv _) hc.1
    next =>
      intro i he
      exact (Finset.mem_sdiff.mp i.property).2
        (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) he))
    next =>
      intro i j hij
      refine (order i.val j.val hij).elim fun r hr => Exists.intro r (And.intro ?_ hr.2)
      unfold w
      rw [hr.1, mul_right_comm]

/-- The lower bound on the dimension of the span of the coordinates. -/
theorem finrank_power_span
    (tot : forall a b : R, Dvd.dvd a b \/ Dvd.dvd b a)
    (rho : AlgHom K R K) (v x : I -> R)
    (hv : forall i, Not (v i = 0))
    (order : forall i j, i < j -> exists r : R, v j = v i * r /\ rho r = 0)
    (hx : Function.Injective (Function.comp rho x))
    (b : Fin t -> R) (hb : Not (b = 0)) :
    Fintype.card I <
      finrank K (Submodule.span K (Set.range fun i => v i * powerValue b (x i))) + t := by
  refine (independent_power_subset tot rho v x hv order hx b hb).elim fun s hs => ?_
  apply hs.1.trans_le
  apply Nat.add_le_add_right
  have eq := finrank_span_eq_card hs.2
  rw [Fintype.card_coe] at eq
  rw [<- eq]
  have : Module.Finite K (Submodule.span K (Set.range fun i => v i * powerValue b (x i))) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  intro z hz
  exact hz.elim fun i hi => Exists.intro i.val hi

omit [LinearOrder I] [IsDomain R] in
/-- The span of the coordinates loses at least one dimension for each
independent constant row annihilating the vector. -/
theorem rank_add_finrank_span_le {m : Type*} [Finite m]
    (A : Matrix m I K) (z : I -> R)
    (hz : forall j, Finset.univ.sum (fun i => HSMul.hSMul (A j i) (z i)) = 0) :
    A.rank + finrank K (Submodule.span K (Set.range z)) <= Fintype.card I := by
  classical
  let f : LinearMap (RingHom.id K) (I -> K) R :=
    { toFun := fun b => Finset.univ.sum fun i => HSMul.hSMul (b i) (z i)
      map_add' := by
        intro b c
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r b
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hrow : Submodule.span K (Set.range A.row) <= LinearMap.ker f := by
    apply Submodule.span_le.mpr
    intro x hx
    refine hx.elim fun j hj => ?_
    rw [<- hj]
    exact LinearMap.mem_ker.mpr (hz j)
  have hcol : Submodule.span K (Set.range z) <= LinearMap.range f := by
    apply Submodule.span_le.mpr
    intro x hx
    refine hx.elim fun j hj => Exists.intro (fun i => if i = j then 1 else 0) ?_
    rw [<- hj]
    change Finset.univ.sum (fun i => HSMul.hSMul (if i = j then (1 : K) else 0) (z i)) = _
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    next => rw [ite_eq_left rfl, one_smul]
    next =>
      intro i _ hi
      rw [ite_eq_right hi, zero_smul]
  rw [rank_eq_finrank_span_row]
  have h := Nat.add_le_add (Submodule.finrank_mono hrow) (Submodule.finrank_mono hcol)
  rwa [add_comm (finrank K (LinearMap.ker f)), LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card] at h

/-- Every projection of rank at least t detects every nonzero
combination of t weighted power columns, simultaneously. -/
theorem power_projection_detects {m : Type*} [Finite m]
    (tot : forall a b : R, Dvd.dvd a b \/ Dvd.dvd b a)
    (rho : AlgHom K R K) (v x : I -> R)
    (hv : forall i, Not (v i = 0))
    (order : forall i j, i < j -> exists r : R, v j = v i * r /\ rho r = 0)
    (hx : Function.Injective (Function.comp rho x))
    (A : Matrix m I K) (ha : t <= A.rank) (b : Fin t -> R)
    (hz : forall j, Finset.univ.sum
      (fun i => HSMul.hSMul (A j i) (v i * powerValue b (x i))) = 0) :
    b = 0 := by
  by_contra hb
  have lower := finrank_power_span tot rho v x hv order hx b hb
  have upper := rank_add_finrank_span_le A (fun i => v i * powerValue b (x i)) hz
  omega

end Matrix

end
