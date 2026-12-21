/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.FrobeniusRank
import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Rank losses and the height of an integral matrix

Bound rank losses modulo pairwise coprime ideals over a number field
using one common nonzero minor. The archimedean estimate uses the
complex Gram matrix independently at each infinite place.
-/

set_option autoImplicit false
noncomputable section
open NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Compare ideal norms with archimedean sizes on one integral entry.
Multiplicity is one at real places and two at complex places. -/
theorem absNorm_le_prod_infinitePlaces {I : Ideal (RingOfIntegers K)}
    {x : RingOfIntegers K} (hx : Not (x = 0)) (h : Membership.mem I x) :
    (Ideal.absNorm I : Real) <= Finset.univ.prod fun v : InfinitePlace K =>
      v (x : K) ^ v.mult := by
  have hle := Int.le_abs_of_dvd (Algebra.norm_ne_zero_iff.mpr hx)
    (Ideal.absNorm_dvd_norm_of_mem h)
  rw [InfinitePlace.prod_eq_abs_norm, <- Algebra.coe_norm_int]
  exact_mod_cast hle

/-- A nonzero residue represented by a positive integer below the
modulus remains nonzero over every number field. Scaling the
residual therefore forces this much archimedean size in aggregate. -/
theorem pow_le_prod_scaled_residual {D M s : Nat} (pos : 0 < D) (lt : D < M)
    (hs : 0 < s) (z : RingOfIntegers K) :
    (s : Real) ^ Module.finrank Rat K <=
      Finset.univ.prod fun v : InfinitePlace K =>
        v ((s : K) * ((D : K) - M * (z : K))) ^ v.mult := by
  have nz : Not ((D : RingOfIntegers K) - M * z = 0) := by
    intro eq
    have h := congrArg (Algebra.norm Int) (sub_eq_zero.mp eq)
    rw [map_mul, Algebra.norm_natCast, Algebra.norm_natCast,
      RingOfIntegers.rank] at h
    have dv : Dvd.dvd ((M : Int) ^ Module.finrank Rat K)
        ((D : Int) ^ Module.finrank Rat K) :=
      Exists.intro _ h
    have hn : Dvd.dvd (M ^ Module.finrank Rat K) (D ^ Module.finrank Rat K) := by
      apply Int.natCast_dvd_natCast.mp
      simpa only [Nat.cast_pow] using dv
    exact (not_lt_of_ge (Nat.le_of_dvd (Nat.pow_pos pos) hn))
      (Nat.pow_lt_pow_left lt (Nat.ne_of_gt Module.finrank_pos))
  let x := (s : RingOfIntegers K) * ((D : RingOfIntegers K) - M * z)
  have hx : Not (x = 0) := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)) nz
  have mem : Membership.mem (Ideal.span {(s : RingOfIntegers K)}) x :=
    Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  have h := absNorm_le_prod_infinitePlaces hx mem
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow] at h
  have eq : (x : K) = (s : K) * ((D : K) - M * (z : K)) := by
    change algebraMap (RingOfIntegers K) K x = _
    simp only [x, map_sub, map_mul, map_natCast]
  simp only [eq] at h
  exact h

/-- When the target is at most half the modulus, shifting the local
sizes by the target restores its full scale in the geometric mean.
The unshifted norm of a nonzero residue can be just one. -/
theorem pow_le_prod_shifted_residual {a M : Nat} (gap : a + a <= M)
    (z : RingOfIntegers K) :
    ((a : Real) + a) ^ Module.finrank Rat K <=
      Finset.univ.prod fun v : InfinitePlace K =>
        ((a : Real) + v ((a : K) - M * (z : K))) ^ v.mult := by
  have base : ((a : Real) + a) ^ Module.finrank Rat K =
      Finset.univ.prod fun v : InfinitePlace K => ((a : Real) + a) ^ v.mult := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  by_cases hz : z = 0
  next =>
    rw [base]
    refine le_of_eq (Finset.prod_congr rfl (fun v _ => ?_))
    rw [hz, show ((0 : RingOfIntegers K) : K) = 0 from map_zero
      (algebraMap (RingOfIntegers K) K), mul_zero, sub_zero, v.map_natCast]
  have one : (1 : Real) <= Finset.univ.prod fun v : InfinitePlace K =>
      v (z : K) ^ v.mult := by
    have bound := absNorm_le_prod_infinitePlaces hz
      (show Membership.mem (Top.top : Ideal (RingOfIntegers K)) z from Submodule.mem_top)
    simpa only [Ideal.absNorm_top, Nat.cast_one] using bound
  have loc (v : InfinitePlace K) :
      ((a : Real) + a) * v (z : K) <= (a : Real) + v ((a : K) - M * (z : K)) := by
    have sub : v ((M : K) * (z : K)) <= v (a : K) + v ((a : K) - M * (z : K)) := by
      have he := norm_sub_le (v.embedding (a : K))
        (v.embedding ((a : K) - M * (z : K)))
      rw [<- map_sub, sub_sub_cancel] at he
      simpa only [InfinitePlace.norm_embedding_eq] using he
    rw [map_mul, v.map_natCast, v.map_natCast] at sub
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast gap :
      (a : Real) + a <= (M : Real)) (apply_nonneg v (z : K))).trans sub
  refine le_trans (le_mul_of_one_le_right (by positivity) one) ?_
  rw [base, <- Finset.prod_mul_distrib]
  gcongr with v
  rw [<- mul_pow]
  gcongr
  exact loc v

/-- Arbitrary archimedean error bounds can differ between infinite
places. Only the variation of one global integral coefficient is used.
The weighted mean of the combined sizes pays the full target. -/
theorem target_le_sum_place_budgets {a M : Nat} (gap : a + a <= M)
    (z : RingOfIntegers K) (b : InfinitePlace K -> Real)
    (hb : forall v : InfinitePlace K, v ((a : K) - M * (z : K)) <= b v) :
    (Module.finrank Rat K : Real) * a <=
      Finset.univ.sum fun v : InfinitePlace K => (v.mult : Real) * b v := by
  let d := Module.finrank Rat K
  let f (v : InfinitePlace K) := (a : Real) + v ((a : K) - M * (z : K))
  have hd : 0 < d := Module.finrank_pos
  have hr : (0 : Real) < d := Nat.cast_pos.mpr hd
  have hsum : (Finset.univ.sum fun v : InfinitePlace K => (v.mult : Real)) = d := by
    rw [<- Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hn (v : InfinitePlace K) : 0 <= f v := add_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  have mean := Real.geom_mean_le_arith_mean Finset.univ
    (fun v : InfinitePlace K => (v.mult : Real)) f (fun _ _ => Nat.cast_nonneg _)
    (by rw [hsum]; exact hr) (fun v _ => hn v)
  simp only [Real.rpow_natCast, hsum] at mean
  have h : (a : Real) + a <=
      (Finset.univ.sum fun v : InfinitePlace K => (v.mult : Real) * f v) / d := by
    refine le_trans ?_ mean
    have p := Real.rpow_le_rpow (by positivity)
      (pow_le_prod_shifted_residual gap z) (inv_nonneg.mpr hr.le)
    rw [Real.pow_rpow_inv_natCast (by positivity) hd.ne'] at p
    exact p
  have budget : (Finset.univ.sum fun v : InfinitePlace K => (v.mult : Real) * f v) <=
      Finset.univ.sum fun v : InfinitePlace K => (v.mult : Real) * ((a : Real) + b v) :=
    Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (hb v)) (Nat.cast_nonneg _)
  simp only [mul_add, Finset.sum_add_distrib, <- Finset.sum_mul, hsum] at budget
  have left := mul_le_mul_of_nonneg_right h hr.le
  rw [div_eq_mul_inv, mul_assoc, inv_mul_eq_div, div_self hr.ne', mul_one, add_mul,
    mul_comm (a : Real)] at left
  exact le_of_add_le_add_left (left.trans budget)

end NumberField

namespace Matrix

variable {n m : Type*} [Fintype n] [Fintype m]

/-- A perturbation in an ideal contributes one ideal factor per
missing rank. The ideal need not be principal. -/
theorem det_mem_ideal_pow [DecidableEq n] {A F : Type*} [CommRing A] [Field F]
    (f : RingHom A F) (hf : Function.Injective f) (I : Ideal A)
    (C N : Matrix n n A) (hN : forall i j, Membership.mem I (N i j))
    {r : Nat} (hr : (C.map f).rank <= r) :
    Membership.mem (I ^ (Fintype.card n - r)) (C + N).det := by
  let D : MultilinearMap A (fun _ : n => n -> A) A :=
    detRowAlternating.toMultilinearMap
  rw [add_comm]
  change Membership.mem _ (D ((fun i => N i) + (fun i => C i)))
  rw [D.map_add_univ]
  apply Submodule.sum_mem
  intro t _
  let M : Matrix n n A := Matrix.of (t.piecewise N C)
  change Membership.mem _ M.det
  by_cases hzero : M.det = 0
  next => rw [hzero]; exact Submodule.zero_mem _
  have hdet : Not ((M.map f).det = 0) := by
    change Not ((f.mapMatrix M).det = 0)
    rw [<- f.map_det]
    exact fun h => hzero (hf (h.trans (map_zero f).symm))
  have count : Fintype.card n - r <= t.card := by
    have hrow := (linearIndependent_rows_of_det_ne_zero hdet).comp
      (fun i : (Finset.univ \ t : Finset n) => i.val) Subtype.val_injective
    let rows := (C.map f).submatrix (fun i : (Finset.univ \ t : Finset n) => i.val) id
    have eq : rows.row = fun i => (M.map f) i.val := by
      funext i j
      change f (C i.val j) = f (t.piecewise N C i.val j)
      simp only [Finset.piecewise, ite_eq_right (Finset.mem_sdiff.mp i.property).2]
    have hcard : rows.rank = (Finset.univ \ t).card := by
      rw [rank_eq_finrank_span_row, finrank_span_eq_card (show LinearIndependent F rows.row by
        rw [eq]; exact hrow), Fintype.card_coe]
    have hle : rows.rank <= r := (rank_submatrix_le _ _ _).trans hr
    rw [hcard, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hle
    omega
  apply Ideal.pow_le_pow_right count
  rw [<- det_transpose, det_apply']
  apply Submodule.sum_mem
  intro s _
  apply Ideal.mul_mem_left
  rw [<- Finset.prod_sdiff (Finset.subset_univ t)]
  apply Ideal.mul_mem_left
  rw [<- Finset.prod_const]
  apply Ideal.prod_mem_prod
  intro i hi
  change Membership.mem I (t.piecewise N C i (s i))
  simp only [Finset.piecewise, ite_eq_left hi]
  exact hN _ _

/-- The squared modulus of a complex determinant is bounded in terms
of the mean squared row norm. The empty determinant is included. -/
theorem normSq_det_le_mean_pow [DecidableEq n] (A : Matrix n n Complex) :
    Norm.norm A.det ^ 2 <=
      ((Finset.univ.sum fun i => Finset.univ.sum fun j => Norm.norm (A i j) ^ 2) /
        (Fintype.card n : Real)) ^ Fintype.card n := by
  let H := isHermitian_mul_conjTranspose_self A
  let a := H.eigenvalues
  have ha (i : n) : 0 <= a i := eigenvalues_self_mul_conjTranspose_nonneg A i
  have detEq : Norm.norm A.det ^ 2 = Finset.univ.prod a := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod, <- Complex.normSq_eq_norm_sq, <- Complex.mul_conj]
    have e := H.det_eq_prod_eigenvalues
    simp only [det_mul, det_conjTranspose, Complex.star_def] at e
    exact e
  have tr : (Finset.univ.sum fun i =>
      Finset.univ.sum fun j => Norm.norm (A i j) ^ 2) = Finset.univ.sum a := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, <- Complex.normSq_eq_norm_sq, <- Complex.mul_conj]
    have e := H.trace_eq_sum_eigenvalues
    simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.star_def] at e
    exact e
  rw [detEq, tr]
  by_cases hn : Fintype.card n = 0
  next =>
    have : IsEmpty n := Fintype.card_eq_zero_iff.mp hn
    simp
  have hs : (0 : Real) < (Finset.univ.sum fun _ : n => (1 : Real)) := by
    simpa using (Nat.pos_of_ne_zero hn)
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) a
    (fun _ _ => zero_le_one) hs (fun i _ => ha i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    one_mul] at h
  have hp := Finset.prod_nonneg (s := Finset.univ) (f := a) (fun i _ => ha i)
  rw [<- Real.rpow_inv_natCast_pow hp hn]
  gcongr

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- An archimedean estimate on a minor uses the norm of the full
matrix and the size of the minor. -/
theorem place_det_submatrix_sq_le (A : Matrix m n K) (w : InfinitePlace K)
    {l : Type*} [Fintype l] [DecidableEq l] (u : l -> m) (v : l -> n)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    w (A.submatrix u v).det ^ 2 <=
      ((Finset.univ.sum fun i => Finset.univ.sum fun j => w (A i j) ^ 2) /
        (Fintype.card l : Real)) ^ Fintype.card l := by
  let B := A.map (fun x => w x)
  have h := frobeniusSq_submatrix_le B hu hv
  rw [<- InfinitePlace.norm_embedding_eq, RingHom.map_det]
  refine le_trans (normSq_det_le_mean_pow _) ?_
  have eq : (Finset.univ.sum fun i =>
      Finset.univ.sum fun j => Norm.norm ((w.embedding.mapMatrix (A.submatrix u v)) i j)^2) =
      (B.submatrix u v).frobeniusSq := by
    simp only [frobeniusSq, B, RingHom.mapMatrix_apply, Matrix.map_apply,
      submatrix_apply, InfinitePlace.norm_embedding_eq]
  rw [eq]
  change _ <= (B.frobeniusSq / _) ^ _
  have nn : 0 <= (B.submatrix u v).frobeniusSq :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  gcongr

/-- The total rank loss at pairwise coprime ideals is bounded by
the archimedean energy of one global matrix. The approximations may
differ at every ideal. For rank zero both sides are one. -/
theorem prod_absNorm_rank_loss_le {L : Type*} [Fintype L]
    (A : Matrix m n (RingOfIntegers K)) (r : Nat)
    (rankA : (A.map (algebraMap (RingOfIntegers K) K)).rank = r)
    (J : L -> Ideal (RingOfIntegers K))
    (cop : Pairwise fun a b => IsCoprime (J a) (J b))
    (C : L -> Matrix m n (RingOfIntegers K)) (k : L -> Nat)
    (rankC : forall a, ((C a).map (algebraMap (RingOfIntegers K) K)).rank <= k a)
    (close : forall a i j, Membership.mem (J a) (A i j - C a i j)) :
    (Finset.univ.prod fun a => (Ideal.absNorm (J a) : Real) ^ (r - k a))^2 <=
      Finset.univ.prod fun w : InfinitePlace K =>
        (((Finset.univ.sum fun i => Finset.univ.sum fun j => w (A i j : K) ^ 2) /
          (r : Real)) ^ r) ^ w.mult := by
  classical
  let f := algebraMap (RingOfIntegers K) K
  have hex : _root_.Exists fun u : Fin r -> m => _root_.Exists fun v : Fin r -> n =>
      And (Function.Injective u)
        (And (Function.Injective v) (Not (((A.map f).submatrix u v).det = 0))) := by
    subst r
    exact exists_rank_minor (A.map f)
  refine _root_.Exists.elim hex (fun u hu => ?_)
  refine _root_.Exists.elim hu (fun v hv => ?_)
  let M := A.submatrix u v
  have hmap : f M.det = ((A.map f).submatrix u v).det := f.map_det M
  have hdet : Not (M.det = 0) := by
    intro h
    exact hv.2.2 (hmap.symm.trans ((congrArg f h).trans (map_zero f)))
  let I := Finset.univ.prod fun a => J a ^ (r - k a)
  have hI : Membership.mem I M.det := by
    have hcop : ((Finset.univ : Finset L) : Set L).Pairwise
        (fun a b => IsCoprime (J a ^ (r - k a)) (J b ^ (r - k b))) := by
      intro a _ b _ hab
      exact (cop hab).pow
    unfold I
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := fun a => J a ^ (r - k a)) hcop]
    apply Ideal.mem_iInf.mpr
    intro a
    apply Ideal.mem_iInf.mpr
    intro _
    let R := (C a).submatrix u v
    have hR : (R.map f).rank <= k a :=
      (rank_submatrix_le ((C a).map f) u v).trans (rankC a)
    have he := det_mem_ideal_pow f RingOfIntegers.coe_injective (J a) R (M - R)
      (fun i j => close a (u i) (v j)) hR
    rw [Fintype.card_fin, add_sub_cancel] at he
    exact he
  have lower := absNorm_le_prod_infinitePlaces hdet hI
  have eq : (Ideal.absNorm I : Real) =
      Finset.univ.prod fun a => (Ideal.absNorm (J a) : Real) ^ (r - k a) := by
    simp only [I, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  rw [<- eq]
  refine le_trans (sq_le_sq' (le_trans (neg_nonpos.mpr
    ((Nat.cast_nonneg _).trans lower)) (Nat.cast_nonneg _)) lower) ?_
  rw [<- Finset.prod_pow]
  have loc (w : InfinitePlace K) := place_det_submatrix_sq_le (A.map f) w u v hv.1 hv.2.1
  simp only [Fintype.card_fin, <- hmap] at loc
  gcongr with w
  rw [<- pow_mul, Nat.mul_comm, pow_mul]
  gcongr
  exact loc w

omit [NumberField K] [Fintype m] in
/-- Factor a residue matrix through its column space and lift the
two factors separately. No section of rings is required. -/
theorem exists_lift_rank_le [Finite m] {R : Type*} [CommRing R] (f : RingHom R K)
    (I : Ideal R) [I.IsMaximal] (A : Matrix m n R) :
    _root_.Exists fun B : Matrix m n R =>
      And ((B.map f).rank <= (A.map (Ideal.Quotient.mk I)).rank)
        (forall i j, Membership.mem I (A i j - B i j)) := by
  classical
  let := Fintype.ofFinite m
  let := Ideal.Quotient.field I
  let F := HasQuotient.Quotient R I
  let q := Ideal.Quotient.mk I
  let D := A.map q
  let V := Submodule.span F (Set.range D.col)
  let c (j : n) : V := Subtype.mk (D.col j) (Submodule.subset_span (Set.mem_range_self j))
  let b := Module.finBasisOfFinrankEq F V D.rank_eq_finrank_span_cols.symm
  let lift := Function.surjInv (Ideal.Quotient.mk_surjective (I := I))
  let U : Matrix m (Fin D.rank) R := Matrix.of fun i l => lift ((b l).val i)
  let W : Matrix (Fin D.rank) n R := Matrix.of fun l j => lift (b.repr (c j) l)
  refine _root_.Exists.intro (U * W) (And.intro ?_ ?_)
  next =>
    have eq : (U * W).map f = U.map f * W.map f := by
      ext i j
      simp only [map_apply, mul_apply, _root_.map_sum, _root_.map_mul]
    rw [eq]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (Fintype.card_fin _).le)
  next =>
    intro i j
    apply Ideal.Quotient.eq.mp
    have h := congrArg (fun x : V => x.val i) (b.sum_repr (c j))
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul] at h
    simp only [mul_apply, _root_.map_sum, _root_.map_mul, U, W, of_apply, lift,
      Function.surjInv_eq]
    rw [Finset.sum_congr rfl (fun l _ => mul_comm _ _)]
    exact h.symm

/-- Product inequality with the actual ranks of the reductions.
All ideals use the same matrix and may lie over different primes. -/
theorem prod_absNorm_residue_rank_le {L : Type*} [Fintype L]
    (A : Matrix m n (RingOfIntegers K)) (r : Nat)
    (rankA : (A.map (algebraMap (RingOfIntegers K) K)).rank = r)
    (J : L -> Ideal (RingOfIntegers K)) [forall a, (J a).IsMaximal]
    (distinct : Function.Injective J) :
    (Finset.univ.prod fun a => (Ideal.absNorm (J a) : Real) ^
      (r - (A.map (Ideal.Quotient.mk (J a))).rank))^2 <=
      Finset.univ.prod fun w : InfinitePlace K =>
        (((Finset.univ.sum fun i => Finset.univ.sum fun j => w (A i j : K) ^ 2) /
          (r : Real)) ^ r) ^ w.mult := by
  let lift := fun a => exists_lift_rank_le (algebraMap (RingOfIntegers K) K) (J a) A
  exact prod_absNorm_rank_loss_le A r rankA J
    (fun _ _ h => Ideal.isCoprime_of_isMaximal (fun e => h (distinct e)))
    (fun a => (lift a).choose) _ (fun a => (lift a).choose_spec.1)
    (fun a => (lift a).choose_spec.2)

end Matrix
end
