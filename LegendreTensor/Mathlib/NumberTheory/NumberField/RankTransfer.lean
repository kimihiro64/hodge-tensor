/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.NumberTheory.NumberField.RankHeight
import Mathlib.RingTheory.Nullstellensatz

/-!
# Transferring a failure of linear span from residue fields

Consider a matrix A and an extension B by test columns. Linear
measurements over the residue fields kill A and distinguish some
of the additional columns. Independent measurements in excess of
the generic rank difference must come from rank losses in A.
The cost at infinity therefore uses A alone.
-/

set_option autoImplicit false

noncomputable section
open NumberField Module

namespace Matrix

variable {m n t : Type*} [Fintype n] [Fintype t]

/-- A nonzero minor after specialization was nonzero before it. -/
theorem rank_specialize_le [Finite m] {R K F : Type*} [CommRing R] [Field K] [Field F]
    (A : Matrix m n R) (f : RingHom R K) (hf : Function.Injective f) (q : RingHom R F) :
    (A.map q).rank <= (A.map f).rank := by
  classical
  refine (exists_rank_minor (A.map q)).elim fun i hi => hi.elim fun j hj => ?_
  have neq : Not (((A.map f).submatrix i j).det = 0) := by
    intro h
    have ef : f (A.submatrix i j).det = ((A.map f).submatrix i j).det :=
      f.map_det (A.submatrix i j)
    have eq : q (A.submatrix i j).det = ((A.map q).submatrix i j).det :=
      q.map_det (A.submatrix i j)
    have z := hf (ef.trans (h.trans (map_zero f).symm))
    exact hj.2.2 (eq.symm.trans ((congrArg q z).trans (map_zero q)))
  have bound := rank_submatrix_le (A.map f) i j
  rw [rank_of_det_ne_zero neq, Fintype.card_fin] at bound
  exact bound

/-- A residue measurement of rank d on the larger span that kills
the smaller one consumes at least d new dimensions. -/
theorem rank_cost_of_measurement {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    (A : Matrix m n F) (B : Matrix m t F) (read : LinearMap (RingHom.id F) (m -> F) W)
    (sub : A.mulVecLin.range <= B.mulVecLin.range)
    (kill : A.mulVecLin.range <= read.ker) :
    A.rank + finrank F (read.comp B.mulVecLin).range <= B.rank := by
  let S := B.mulVecLin.range
  let g := read.domRestrict S
  have small : A.rank <= finrank F g.ker := by
    rw [rank, <- S.finrank_map_subtype_eq]
    apply Submodule.finrank_mono
    intro x hx
    exact Submodule.mem_map.mpr
      (_root_.Exists.intro (Subtype.mk x (sub hx)) (And.intro (kill hx) rfl))
  have big : (read.comp B.mulVecLin).range <= g.range := by
    intro y hy
    refine (LinearMap.mem_range.mp hy).elim fun x hx => ?_
    exact LinearMap.mem_range.mpr (_root_.Exists.intro (B.mulVecLin.rangeRestrict x) hx)
  rw [add_comm]
  exact (Nat.add_le_add (Submodule.finrank_mono big) small).trans_eq
    g.finrank_range_add_finrank_ker

/-- The local excess can only be supplied by a loss in the original
matrix. The test columns in B may change the global rank by s. -/
theorem rank_cost_of_specialization [Finite m] {R K F W : Type*}
    [CommRing R] [Field K] [Field F] [AddCommGroup W] [Module F W]
    (A : Matrix m n R) (B : Matrix m t R)
    (f : RingHom R K) (hf : Function.Injective f) (q : RingHom R F)
    (read : LinearMap (RingHom.id F) (m -> F) W)
    (sub : (A.map q).mulVecLin.range <= (B.map q).mulVecLin.range)
    (kill : (A.map q).mulVecLin.range <= read.ker)
    (s : Nat) (upper : (B.map f).rank <= (A.map f).rank + s) :
    finrank F (read.comp (B.map q).mulVecLin).range - s <=
      (A.map f).rank - (A.map q).rank := by
  have h := (rank_cost_of_measurement _ _ read sub kill).trans
    ((rank_specialize_le B f hf q).trans upper)
  omega

/-- A rank witness over any residue field bounds the dimension
of the characteristic-zero space supplying the columns. -/
theorem rank_specialize_le_finrank [Finite m]
    {R K F V : Type*} [CommRing R] [Field K] [Field F] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (C : Matrix m n R)
    (f : RingHom R K) (hf : Function.Injective f) (q : RingHom R F)
    (read : LinearMap (RingHom.id K) V (m -> K))
    (cols : forall j, Membership.mem read.range ((C.map f).col j)) :
    (C.map q).rank <= finrank K V := by
  apply le_trans (rank_specialize_le C f hf q)
  rw [rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono ?_) read.finrank_range_le
  apply Submodule.span_le.mpr
  intro y hy
  refine hy.elim fun j hj => ?_
  rw [<- hj]
  exact cols j

/-- A full generic minor survives at one of the reductions if
its nonzero integer coordinate is too small for the common divisor.
The ring may have transcendental parameters. -/
theorem exists_preserved_rank [Finite m] {R K L : Type*} [CommRing R] [Field K]
    {F : L -> Type*} [forall a, Field (F a)]
    (A : Matrix m n R) (f : RingHom R K) (hf : Function.Injective f)
    (q : forall a, RingHom R (F a)) (r : Nat) (gen : (A.map f).rank = r)
    (M : Int) (coord : R -> Int)
    (small : forall (i : Fin r -> m) (j : Fin r -> n),
      Not ((A.submatrix i j).det = 0) ->
      Not (coord (A.submatrix i j).det = 0) /\ |coord (A.submatrix i j).det| < M)
    (divides : forall (i : Fin r -> m) (j : Fin r -> n),
      (forall a, q a (A.submatrix i j).det = 0) -> Dvd.dvd M (coord (A.submatrix i j).det)) :
    _root_.Exists fun a => (A.map (q a)).rank = r := by
  classical
  subst r
  refine (exists_rank_minor (A.map f)).elim fun i hi => hi.elim fun j hj => ?_
  let D := (A.submatrix i j).det
  have nz : Not (D = 0) := by
    intro e
    have h : f D = ((A.map f).submatrix i j).det := f.map_det (A.submatrix i j)
    exact hj.2.2 (h.symm.trans ((congrArg f e).trans (map_zero f)))
  by_contra miss
  have van (a : L) : q a D = 0 := by
    by_contra h
    have eq : q a D = ((A.map (q a)).submatrix i j).det := (q a).map_det (A.submatrix i j)
    rw [eq] at h
    have sub := rank_submatrix_le (A.map (q a)) i j
    rw [rank_of_det_ne_zero h, Fintype.card_fin] at sub
    exact miss (_root_.Exists.intro a (le_antisymm (rank_specialize_le A f hf (q a)) sub))
  exact (not_lt_of_ge (Int.le_abs_of_dvd (small i j nz).1 (divides i j van))) (small i j nz).2

/-- At a place preserving the rank of A, failure of membership
in the span is a characteristic-zero obstruction as well. -/
theorem notMem_span_of_preserved_rank [Finite m]
    {R K F : Type*} [CommRing R] [Field K] [Field F]
    (A : Matrix m n R) (z : m -> R) (f : RingHom R K) (hf : Function.Injective f)
    (q : RingHom R F) (eq : (A.map q).rank = (A.map f).rank)
    (miss : Not (Membership.mem (Submodule.span F (Set.range (A.map q).col))
      (fun i => q (z i)))) :
    Not (Membership.mem (Submodule.span K (Set.range (A.map f).col))
      (fun i => f (z i))) := by
  classical
  let B : Matrix m (Option n) R := Matrix.of fun i j => j.elim (z i) (A i)
  intro hit
  have sub : Submodule.span K (Set.range (B.map f).col) <=
      Submodule.span K (Set.range (A.map f).col) := by
    apply Submodule.span_le.mpr
    intro x hx
    refine hx.elim fun j hj => ?_
    rw [<- hj]
    cases j with
    | none => exact hit
    | some j =>
      exact Submodule.subset_span (Set.mem_range_self (f := (A.map f).col) j)
  have le : Submodule.span F (Set.range (A.map q).col) <=
      Submodule.span F (Set.range (B.map q).col) := by
    apply Submodule.span_mono
    intro x hx
    refine hx.elim fun j hj => ?_
    exact _root_.Exists.intro (some j) hj
  have bound : (B.map q).rank <= (A.map q).rank := by
    rw [eq]
    apply le_trans (rank_specialize_le B f hf q)
    rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono sub
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols] at bound
  apply miss
  rw [Submodule.eq_of_le_of_finrank_le le bound]
  exact Submodule.subset_span (Set.mem_range_self (f := (B.map q).col) none)

section NumberField

variable [Fintype m] {K : Type*} [Field K] [NumberField K] {L : Type*} [Fintype L]

/-- A product formula for the excess dimension observed at finite
places. The cost involves no size estimates on the added columns. -/
theorem prod_absNorm_rank_excess_le
    (A : Matrix m n (RingOfIntegers K)) (B : Matrix m t (RingOfIntegers K))
    (r s : Nat) (rankA : (A.map (algebraMap (RingOfIntegers K) K)).rank = r)
    (bound : (B.map (algebraMap (RingOfIntegers K) K)).rank <= r + s)
    (J : L -> Ideal (RingOfIntegers K)) [forall a, (J a).IsMaximal]
    (distinct : Function.Injective J)
    (pos : forall a, 0 < Ideal.absNorm (J a))
    (d : L -> Nat)
    (localRank : forall a, (A.map (Ideal.Quotient.mk (J a))).rank + d a <=
      (B.map (Ideal.Quotient.mk (J a))).rank) :
    (Finset.univ.prod fun a => (Ideal.absNorm (J a) : Real) ^ (d a - s))^2 <=
      Finset.univ.prod fun w : InfinitePlace K =>
        (((Finset.univ.sum fun i => Finset.univ.sum fun j => w (A i j : K) ^ 2) /
          (r : Real)) ^ r) ^ w.mult := by
  refine le_trans ?_ (prod_absNorm_residue_rank_le A r rankA J distinct)
  have step (a : L) :
      (Ideal.absNorm (J a)) ^ (d a - s) <=
        (Ideal.absNorm (J a)) ^ (r - (A.map (Ideal.Quotient.mk (J a))).rank) := by
    let := Ideal.Quotient.field (J a)
    have h := (localRank a).trans
      ((rank_specialize_le B _ RingOfIntegers.coe_injective (Ideal.Quotient.mk (J a))).trans bound)
    apply Nat.pow_le_pow_right (pos a)
    omega
  have total := Finset.prod_le_prod (s := Finset.univ) (fun a _ => step a)
  exact_mod_cast Nat.pow_le_pow_left total 2

end NumberField

end Matrix

namespace MvPolynomial

variable {I X R K : Type*} [Fintype I] [CommRing R] [Field K]

/-- A finite coefficient system for the monomial multiples of
the equations. Each equation may use its own set of shifts. -/
def shiftMatrix (P : I -> MvPolynomial X R)
    (s : I -> Finset (Finsupp X Nat)) {k : Nat} (rows : Fin k -> Finsupp X Nat) :
    Matrix (Fin k) (Sigma fun i => s i) R :=
  Matrix.of fun j a => (monomial a.snd.val 1 * P a.fst).coeff (rows j)

/-- A certificate for one forces membership of the constant column
for every choice of coefficient rows with the indicated shifts. -/
theorem constant_mem_of_certificate (P : I -> MvPolynomial X R) (f : RingHom R K)
    (g : I -> MvPolynomial X K)
    (cert : Finset.univ.sum (fun i => g i * map f (P i)) = 1)
    {k : Nat} (rows : Fin k -> Finsupp X Nat) :
    Membership.mem (Submodule.span K (Set.range
      ((shiftMatrix P (fun i => (g i).support) rows).map f).col))
      (fun j => f ((1 : MvPolynomial X R).coeff (rows j))) := by
  let A := (shiftMatrix P (fun i => (g i).support) rows).map f
  let read : LinearMap (RingHom.id K) (MvPolynomial X K) (Fin k -> K) :=
    LinearMap.pi fun j => lcoeff K (rows j)
  have one : (fun j => f ((1 : MvPolynomial X R).coeff (rows j))) = read 1 := by
    funext j
    change _ = (1 : MvPolynomial X K).coeff (rows j)
    rw [<- coeff_map, map_one]
  rw [one, <- cert, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [as_sum (g i), Finset.sum_mul, map_sum]
  apply Submodule.sum_mem
  intro a ha
  let col : Sigma fun j => (g j).support := Sigma.mk i (Subtype.mk a ha)
  have eq : read (monomial a 1 * map f (P i)) = A.col col := by
    funext j
    change (monomial a 1 * map f (P i)).coeff (rows j) =
      f ((monomial a 1 * P i).coeff (rows j))
    rw [<- coeff_map, map_mul, map_monomial, _root_.map_one f]
  have mon : monomial a ((g i).coeff a) =
      HSMul.hSMul ((g i).coeff a) (monomial a (1 : K)) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [mon, smul_mul_assoc, map_smul, eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self col))

/-- A finite test at one family of shifts. The local functionals
can differ at every specialization. All that is needed is a
common integer bound on coordinates of nonzero maximal minors
and joint divisibility when the minor vanishes at every place. -/
theorem notMem_of_joint_tests {L : Type*}
    {F : L -> Type*} [forall a, Field (F a)] (P : I -> MvPolynomial X R)
    (s : I -> Finset (Finsupp X Nat)) {k : Nat} (rows : Fin k -> Finsupp X Nat)
    (f : RingHom R K) (hf : Function.Injective f) (q : forall a, RingHom R (F a))
    (read : forall a, LinearMap (RingHom.id (F a)) (Fin k -> F a) (F a))
    (zero : forall a j, read a (((shiftMatrix P s rows).map (q a)).col j) = 0)
    (one : forall a, Not (read a (fun j => q a ((1 : MvPolynomial X R).coeff (rows j))) = 0))
    (r : Nat) (gen : ((shiftMatrix P s rows).map f).rank = r)
    (M : Int) (coord : R -> Int)
    (small : forall (i : Fin r -> Fin k) (j : Fin r -> Sigma fun h => s h),
      let d := ((shiftMatrix P s rows).submatrix i j).det
      Not (d = 0) -> Not (coord d = 0) /\ |coord d| < M)
    (divides : forall (i : Fin r -> Fin k) (j : Fin r -> Sigma fun h => s h),
      let d := ((shiftMatrix P s rows).submatrix i j).det
      (forall a, q a d = 0) -> Dvd.dvd M (coord d)) :
    Not (Membership.mem (Submodule.span K (Set.range ((shiftMatrix P s rows).map f).col))
      (fun j => f ((1 : MvPolynomial X R).coeff (rows j)))) := by
  let A := shiftMatrix P s rows
  refine (Matrix.exists_preserved_rank A f hf q r gen M coord small divides).elim fun a ha => ?_
  have kill : Submodule.span (F a) (Set.range (A.map (q a)).col) <= (read a).ker := by
    apply Submodule.span_le.mpr
    intro y hy
    refine hy.elim fun j hj => ?_
    rw [<- hj]
    exact zero a j
  apply Matrix.notMem_span_of_preserved_rank A
    (fun j => (1 : MvPolynomial X R).coeff (rows j)) f hf (q a) (ha.trans gen.symm)
  exact fun h => one a (LinearMap.mem_ker.mp (kill h))

omit [Fintype I] in
/-- If every unit certificate can be excluded using some coefficient
projection, there is a common zero. This also applies when an
independent degree bound restricts the possible certificates. -/
theorem exists_zero_of_shift_exclusion [Finite I] [Finite X]
    {E : Type*} [Field E] [Algebra K E] [IsAlgClosed E]
    (P : I -> MvPolynomial X R) (f : RingHom R K)
    (tests : forall s : I -> Finset (Finsupp X Nat),
      _root_.Exists fun k : Nat => _root_.Exists fun rows : Fin k -> Finsupp X Nat =>
        Not (Membership.mem (Submodule.span K (Set.range ((shiftMatrix P s rows).map f).col))
          (fun j => f ((1 : MvPolynomial X R).coeff (rows j))))) :
    _root_.Exists fun x : X -> E => forall i, aeval x (map f (P i)) = 0 := by
  let _ := Fintype.ofFinite I
  let J := Ideal.span (Set.range fun i => map f (P i))
  have proper : Not (J = Top.top) := by
    intro top
    have mem : Membership.mem J 1 := (Ideal.eq_top_iff_one J).mp top
    refine (Ideal.mem_span_range_iff_exists_fun.mp mem).elim fun g hg => ?_
    refine (tests (fun i => (g i).support)).elim fun k hk => hk.elim fun rows hr => ?_
    exact hr (constant_mem_of_certificate P f g hg rows)
  refine (Ideal.exists_le_maximal J proper).elim fun M hm => ?_
  refine (eq_vanishingIdeal_singleton_of_isMaximal E hm.1).elim fun x hx => ?_
  refine _root_.Exists.intro x fun i => ?_
  apply (mem_vanishingIdeal_singleton_iff x _).mp
  rw [<- hx]
  exact hm.2 (Ideal.subset_span (Set.mem_range_self i))

/-- A separate specialization for each finite family of shifts
suffices. The local witnesses need only separate the constant
column, and the output point lies in the chosen algebraically
closed extension. -/
theorem exists_zero_of_residue_tests [Finite X]
    {L E : Type*} [Field E] [Algebra K E] [IsAlgClosed E]
    {F : L -> Type*} [forall a, Field (F a)]
    (P : I -> MvPolynomial X R) (f : RingHom R K) (hf : Function.Injective f)
    (q : forall a, RingHom R (F a))
    (tests : forall s : I -> Finset (Finsupp X Nat),
      _root_.Exists fun k : Nat => _root_.Exists fun rows : Fin k -> Finsupp X Nat =>
      _root_.Exists fun a : L =>
        ((shiftMatrix P s rows).map (q a)).rank = ((shiftMatrix P s rows).map f).rank /\
        Not (Membership.mem (Submodule.span (F a) (Set.range
          ((shiftMatrix P s rows).map (q a)).col))
          (fun j => q a ((1 : MvPolynomial X R).coeff (rows j))))) :
    _root_.Exists fun x : X -> E => forall i, aeval x (map f (P i)) = 0 := by
  apply exists_zero_of_shift_exclusion P f
  intro s
  refine (tests s).elim fun k hk => hk.elim fun rows hr => hr.elim fun a ha => ?_
  exact _root_.Exists.intro k (_root_.Exists.intro rows
    (Matrix.notMem_span_of_preserved_rank _ _ f hf (q a) ha.1 ha.2))

end MvPolynomial

end
