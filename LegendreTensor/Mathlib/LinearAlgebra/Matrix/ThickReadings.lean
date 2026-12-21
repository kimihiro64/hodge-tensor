/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.MixedRecovery
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Reading marked columns at higher precision

Keep an ordinary minor in the top left and append the marked columns.
The bottom rows measure the same matrix. Clearing one small block
forces the determinant of the ordinary minor times the determinant
of the readings into a power of the error ideal.
-/

set_option autoImplicit false

noncomputable section
open NumberField Module

namespace Matrix

-- ASCII name for the block upper triangular determinant identity.
local macro "detUpperBlocks" : term =>
  return Lean.mkIdent (Lean.Name.str `Matrix "det_fromBlocks_zero\u2082\u2081")

variable {m n t : Type*} [Fintype m] [Fintype t]
    {R K : Type*} [CommRing R] [Field K]

/-- Any r-row selection and any d additional readings factor through
the original matrix. -/
theorem reading_block_rank {r d : Nat}
    (B : Matrix m t R) (f : RingHom R K) (i : Fin r -> m) (j : Fin r -> t)
    (Y : Matrix (Fin d) m R) (z : Fin d -> t) :
    ((fromBlocks (B.submatrix i j) (B.submatrix i z)
      ((Y * B).submatrix id j) ((Y * B).submatrix id z)).map f).rank <= (B.map f).rank := by
  classical
  let L : Matrix (Sum (Fin r) (Fin d)) m R :=
    Matrix.of (Sum.elim (fun a => (1 : Matrix m m R) (i a)) (fun a => Y a))
  have eq : fromBlocks (B.submatrix i j) (B.submatrix i z)
      ((Y * B).submatrix id j) ((Y * B).submatrix id z) =
      (L * B).submatrix id (Sum.elim j z) := by
    ext a b
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        exact congrArg (fun M : Matrix m t R => M (i a) (j b)) (Matrix.one_mul B).symm
      | inr b =>
        exact congrArg (fun M : Matrix m t R => M (i a) (z b)) (Matrix.one_mul B).symm
    | inr a => cases b <;> rfl
  have mul : (L * B).map f = L.map f * B.map f := by
    ext a b
    simp only [map_apply, mul_apply, _root_.map_sum, _root_.map_mul]
  rw [eq]
  change ((L * B).map f |>.submatrix id (Sum.elim j z)).rank <= _
  rw [mul]
  exact (rank_submatrix_le _ _ _).trans (rank_mul_le_right _ _)

/-- If the enlarged matrix still has rank at most r, d readings
that annihilate the ordinary columns modulo I cost d factors of I.
The determinant of the marked readings is charged explicitly. -/
theorem reading_det_mem {r d : Nat} (f : RingHom R K) (hf : Function.Injective f)
    (B : Matrix m t R) (small : (B.map f).rank <= r)
    (i : Fin r -> m) (j : Fin r -> t)
    (Y : Matrix (Fin d) m R) (z : Fin d -> t) (I : Ideal R)
    (kill : forall a b, Membership.mem I ((Y * B) a (j b))) :
    Membership.mem (I ^ d) ((B.submatrix i j).det * ((Y * B).submatrix id z).det) := by
  let C := fromBlocks (B.submatrix i j) (B.submatrix i z)
    ((Y * B).submatrix id j) ((Y * B).submatrix id z)
  let M := fromBlocks (B.submatrix i j) (B.submatrix i z)
    0 ((Y * B).submatrix id z)
  have close : forall a b, Membership.mem I ((M - C) a b) := by
    intro a b
    cases a <;> cases b <;> simp [M, C, fromBlocks, kill]
  have h := det_mem_ideal_pow f hf I C (M - C) close
    ((reading_block_rank B f i j Y z).trans small)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel_left,
    add_sub_cancel] at h
  unfold M at h
  rw [detUpperBlocks] at h
  exact h

/-- An inverse modulo the first ideal suffices to cancel a scalar
at every power. -/
theorem cancel_reading_factor (I : Ideal R) (x y u : R)
    (unit : Membership.mem I (1 - y * u)) (d : Nat)
    (h : Membership.mem (I ^ d) (x * y)) : Membership.mem (I ^ d) x := by
  induction d with
  | zero => simp
  | succ d ih =>
    have old := ih (Ideal.pow_le_pow_right (Nat.le_succ d) h)
    have low : Membership.mem (I ^ (d + 1)) (x * (1 - y * u)) := by
      rw [pow_succ]
      exact Ideal.mul_mem_mul old unit
    have all := (I ^ (d + 1)).add_mem low (Ideal.mul_mem_right u _ h)
    rw [mul_sub, mul_one, <- mul_assoc, sub_add_cancel] at all
    exact all

/-- A unit minor of the marked readings makes the full ideal
power divide every ordinary minor of the candidate rank. -/
theorem reading_minor_mem {r d : Nat} (f : RingHom R K) (hf : Function.Injective f)
    (B : Matrix m t R) (small : (B.map f).rank <= r)
    (i : Fin r -> m) (j : Fin r -> t)
    (Y : Matrix (Fin d) m R) (z : Fin d -> t) (I : Ideal R)
    (kill : forall a b, Membership.mem I ((Y * B) a (j b))) (u : R)
    (unit : Membership.mem I (1 - ((Y * B).submatrix id z).det * u)) :
    Membership.mem (I ^ d) (B.submatrix i j).det :=
  cancel_reading_factor I _ _ u unit d (reading_det_mem f hf B small i j Y z I kill)

/-- Measure over a larger ring, then descend the power of the
ideal. Only the original minor needs a global height bound. -/
theorem reading_minor_mem_over {S F : Type*} [CommRing S] [Field F] {r d : Nat}
    (f : RingHom R K) (hf : Function.Injective f)
    (q : RingHom R S) (g : RingHom S F) (hg : Function.Injective g)
    (B : Matrix m t R) (small : (B.map f).rank <= r)
    (i : Fin r -> m) (j : Fin r -> t)
    (Y : Matrix (Fin d) m S) (z : Fin d -> t) (I : Ideal S) (J : Ideal R)
    (descend : forall x, Membership.mem (I ^ d) (q x) -> Membership.mem (J ^ d) x)
    (kill : forall a b, Membership.mem I ((Y * B.map q) a (j b))) (u : S)
    (unit : Membership.mem I (1 - ((Y * B.map q).submatrix id z).det * u)) :
    Membership.mem (J ^ d) (B.submatrix i j).det := by
  have rank : ((B.map q).map g).rank <= r :=
    (rank_specialize_le B f hf (g.comp q)).trans small
  apply descend
  rw [q.map_det]
  exact reading_minor_mem g hg (B.map q) rank i j Y z I kill u unit

variable [Fintype n] [NumberField K]

/-- All local charges must be paid by the same nonzero minor. -/
theorem prod_absNorm_minor_le {L : Type*} [Fintype L]
    (A : Matrix m n (RingOfIntegers K)) (r : Nat)
    (rankA : (A.map (algebraMap (RingOfIntegers K) K)).rank = r)
    (J : L -> Ideal (RingOfIntegers K))
    (cop : Pairwise fun a b => IsCoprime (J a) (J b))
    (d : L -> Nat)
    (divisible : forall a (i : Fin r -> m) (j : Fin r -> n),
      Membership.mem (J a ^ d a) (A.submatrix i j).det) :
    (Finset.univ.prod fun a => (Ideal.absNorm (J a) : Real) ^ (d a))^2 <=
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
  let I := Finset.univ.prod fun a => J a ^ (d a)
  have hI : Membership.mem I M.det := by
    have hcop : ((Finset.univ : Finset L) : Set L).Pairwise
        (fun a b => IsCoprime (J a ^ (d a)) (J b ^ (d b))) := by
      intro a _ b _ hab
      exact (cop hab).pow
    unfold I
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := fun a => J a ^ (d a)) hcop]
    apply Ideal.mem_iInf.mpr
    intro a
    apply Ideal.mem_iInf.mpr
    intro _
    exact divisible a u v
  have lower := absNorm_le_prod_infinitePlaces hdet hI
  have eq : (Ideal.absNorm I : Real) =
      Finset.univ.prod fun a => (Ideal.absNorm (J a) : Real) ^ (d a) := by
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

/-- A strict excess of total precision over every candidate
minor height forces a rank increase. The cost can be concentrated
at one ideal J, including a high power of a prime. -/
theorem rank_lt_of_readings {L : Type*} [Fintype L]
    (A : Matrix m n (RingOfIntegers K)) (B : Matrix m t (RingOfIntegers K))
    (x : n -> t) (sub : forall i j, B i (x j) = A i j)
    (J : L -> Ideal (RingOfIntegers K))
    (cop : Pairwise fun a b => IsCoprime (J a) (J b))
    (d : L -> Nat) (Y : forall a, Matrix (Fin (d a)) m (RingOfIntegers K))
    (z : forall a, Fin (d a) -> t) (invDet : L -> RingOfIntegers K)
    (kill : forall a i j, Membership.mem (J a) ((Y a * B) i (x j)))
    (unit : forall a, Membership.mem (J a) (1 - ((Y a * B).submatrix id (z a)).det * invDet a))
    (gain : forall r : Nat, r <= Fintype.card m -> r <= Fintype.card n ->
      (Finset.univ.prod fun w : InfinitePlace K =>
        (((Finset.univ.sum fun i => Finset.univ.sum fun j => w (A i j : K) ^ 2) /
          (r : Real)) ^ r) ^ w.mult) <
      (Finset.univ.prod fun a => (Ideal.absNorm (J a) : Real) ^ (d a)) ^ 2) :
    (A.map (algebraMap (RingOfIntegers K) K)).rank <
      (B.map (algebraMap (RingOfIntegers K) K)).rank := by
  let f := algebraMap (RingOfIntegers K) K
  apply lt_of_not_ge
  intro bound
  apply not_lt_of_ge _ (gain _ (rank_le_card_height (A.map f)) (rank_le_card_width (A.map f)))
  apply prod_absNorm_minor_le A _ rfl J cop d
  intro a i j
  have h := reading_minor_mem f RingOfIntegers.coe_injective B bound i (fun b => x (j b))
    (Y a) (z a) (J a) (fun row b => kill a row (j b)) (invDet a) (unit a)
  have eq : B.submatrix i (fun b => x (j b)) = A.submatrix i j := by
    apply Matrix.ext
    intro l b
    exact sub (i l) (j b)
  rw [eq] at h
  exact h

/-- Maximal ideals with arbitrarily large residue field. -/
theorem exists_large_place (K : Type*) [Field K] [NumberField K] (N : Nat) :
    _root_.Exists fun J : Ideal (RingOfIntegers K) => J.IsMaximal /\ N < Ideal.absNorm J := by
  refine (Nat.exists_infinite_primes (N + 1)).elim fun p hp => ?_
  let I := Ideal.span {(p : RingOfIntegers K)}
  have norm : Ideal.absNorm I = p ^ finrank Rat K := by
    simp [I, Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank]
  have proper : Not (I = Top.top) := by
    apply mt Ideal.absNorm_eq_one_iff.mpr
    rw [norm]
    exact (lt_of_lt_of_le hp.2.one_lt (Nat.le_self_pow (ne_of_gt finrank_pos) p)).ne'
  refine (Ideal.exists_le_maximal I proper).elim fun J hJ => ?_
  refine _root_.Exists.intro J (And.intro hJ.1 ?_)
  have dvd := Ideal.absNorm_dvd_absNorm_of_le hJ.2
  rw [norm] at dvd
  refine ((Nat.dvd_prime_pow hp.2).mp dvd).elim fun k hk => ?_
  have pos : Not (k = 0) := by
    intro zero
    exact hJ.1.ne_top (Ideal.absNorm_eq_one_iff.mp (by rw [hk.2, zero, pow_zero]))
  rw [hk.2]
  exact lt_of_lt_of_le hp.1 (Nat.le_self_pow pos p)

/-- A single sufficiently large prime certifies any strict rank
gap. This gives completeness, with no bound on the search cost. -/
theorem rankBarrier_iff (A : Matrix m n (RingOfIntegers K)) (B : Matrix m t (RingOfIntegers K)) :
    RankBarrier A B <->
      (A.map (algebraMap (RingOfIntegers K) K)).rank <
        (B.map (algebraMap (RingOfIntegers K) K)).rank := by
  refine Iff.intro rank_lt_of_barrier (fun gap => ?_)
  let f := algebraMap (RingOfIntegers K) K
  refine (exists_rank_minor (B.map f)).elim fun i hi => hi.elim fun j hj => ?_
  let Z := B.submatrix i j
  have nz : Not (Z.det = 0) := by
    intro h
    have eq : f Z.det = ((B.map f).submatrix i j).det := f.map_det Z
    exact hj.2.2 (eq.symm.trans ((congrArg f h).trans (map_zero f)))
  let cost : Fin (Fintype.card m + 1) -> Real := fun r =>
    Finset.univ.prod fun w : InfinitePlace K =>
      (((Finset.univ.sum fun a => Finset.univ.sum fun b => w (A a b : K) ^ 2) /
        (r.val : Real)) ^ r.val) ^ w.mult
  refine (Set.finite_range cost).bddAbove.elim fun H hH => ?_
  refine (exists_nat_gt H).elim fun N hN => ?_
  let D := Algebra.norm Int Z.det
  refine (exists_large_place K (Max.max N D.natAbs)).elim fun J hJ => ?_
  let _ := hJ.1
  let _ := Ideal.Quotient.field J
  let q := Ideal.Quotient.mk J
  have keep : Not (((B.map q).submatrix i j).det = 0) := by
    intro hz
    have eq : q Z.det = ((B.map q).submatrix i j).det := q.map_det Z
    have mem := Ideal.Quotient.eq_zero_iff_mem.mp (eq.trans hz)
    have dn : Not (D = 0) := Algebra.norm_ne_zero_iff.mpr nz
    have le := Int.le_abs_of_dvd dn (Ideal.absNorm_dvd_norm_of_mem mem)
    have bound : Ideal.absNorm J <= D.natAbs := by
      rw [<- Int.natCast_natAbs] at le
      exact_mod_cast le
    exact (not_lt_of_ge bound) (lt_of_le_of_lt (le_max_right _ _) hJ.2)
  have sub := rank_submatrix_le (B.map q) i j
  rw [rank_of_det_ne_zero keep, Fintype.card_fin] at sub
  refine _root_.Exists.intro 1 (_root_.Exists.intro (fun _ => J)
    (And.intro (fun _ => hJ.1) (And.intro (Function.injective_of_subsingleton _) ?_)))
  intro r hr _ cover
  have pos : (A.map q).rank < r :=
    lt_of_le_of_lt (rank_specialize_le A f RingOfIntegers.coe_injective q)
      (lt_of_lt_of_le gap (sub.trans (cover 0)))
  have costBound : cost (Fin.mk r (Nat.lt_succ_of_le hr)) < (Ideal.absNorm J : Real) := by
    refine lt_of_le_of_lt (hH (Set.mem_range_self _)) (lt_trans hN ?_)
    exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hJ.2
  refine lt_of_lt_of_le costBound ?_
  change _ <= (Finset.univ.prod fun _ : Fin 1 =>
    (Ideal.absNorm J : Real) ^ (r - (A.map q).rank)) ^ 2
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
  have a := Nat.le_self_pow (Nat.sub_pos_of_lt pos).ne' (Ideal.absNorm J)
  have b := Nat.le_self_pow (n := 2) (by decide) (Ideal.absNorm J ^ (r - (A.map q).rank))
  exact_mod_cast a.trans b

end Matrix

end
