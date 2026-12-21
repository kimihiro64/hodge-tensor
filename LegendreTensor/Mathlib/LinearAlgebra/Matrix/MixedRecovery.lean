/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorInsertion
import LegendreTensor.Mathlib.NumberTheory.NumberField.RankTransfer
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Independent column readings and recovery from common products

One identity for the unit in a polynomial ideal would express
all marked monomials using the same shifted equations. The
rank losses needed at finite places can exceed the product
bound on the matrix of those equations. This gives a common
zero without presupposing that any residue zero lifts.
-/

set_option autoImplicit false

noncomputable section
open NumberField Module

namespace MvPolynomial

variable {I X R K : Type*} [Fintype I] [CommRing R] [Field K]

/-- Capture many marked monomials on the same coefficient rows.
The ordinary columns are retained in the enlarged matrix. -/
def markedMatrix (P : I -> MvPolynomial X R)
    (s : I -> Finset (Finsupp X Nat)) {k l : Nat}
    (rows : Fin k -> Finsupp X Nat) (marks : Fin l -> Finsupp X Nat) :
    Matrix (Fin k) (Sum (Sigma fun i => s i) (Fin l)) R :=
  Matrix.of fun j => Sum.elim (shiftMatrix P s rows j)
    (fun a => (monomial (marks a) (1 : R)).coeff (rows j))

/-- A unit certificate rewrites each marked monomial on the union
of the translated supports, paying for repeated shifts only once. -/
theorem marked_rank_of_certificate (P : I -> MvPolynomial X R) (f : RingHom R K)
    (g : I -> MvPolynomial X K)
    (cert : Finset.univ.sum (fun i => g i * map f (P i)) = 1)
    (s : I -> Finset (Finsupp X Nat)) {k l : Nat}
    (rows : Fin k -> Finsupp X Nat) (marks : Fin l -> Finsupp X Nat)
    (cover : forall a i x, Membership.mem (g i).support x -> Membership.mem (s i) (marks a + x)) :
    ((markedMatrix P s rows marks).map f).rank <= ((shiftMatrix P s rows).map f).rank := by
  let A := (shiftMatrix P s rows).map f
  let B := (markedMatrix P s rows marks).map f
  let read : LinearMap (RingHom.id K) (MvPolynomial X K) (Fin k -> K) :=
    LinearMap.pi fun j => lcoeff K (rows j)
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  intro y hy
  refine hy.elim fun z hz => ?_
  rw [<- hz]
  cases z with
  | inl j => exact Submodule.subset_span (Set.mem_range_self (f := A.col) j)
  | inr a =>
    let m := monomial (marks a) (1 : K)
    have eq : B.col (Sum.inr a) = read (m * 1) := by
      rw [mul_one]
      funext j
      change f ((monomial (marks a) (1 : R)).coeff (rows j)) =
        (monomial (marks a) (1 : K)).coeff (rows j)
      rw [<- coeff_map, map_monomial, _root_.map_one f]
    change Membership.mem (Submodule.span K (Set.range A.col)) (B.col (Sum.inr a))
    rw [eq, <- cert, Finset.mul_sum, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [as_sum (g i), Finset.sum_mul, Finset.mul_sum, map_sum]
    apply Submodule.sum_mem
    intro x hx
    let c : Sigma fun i => s i := Sigma.mk i (Subtype.mk _ (cover a i x hx))
    have slot : read (monomial (marks a + x) 1 * map f (P i)) = A.col c := by
      funext j
      change (monomial (marks a + x) 1 * map f (P i)).coeff (rows j) =
        f ((monomial (marks a + x) 1 * P i).coeff (rows j))
      rw [<- coeff_map, map_mul, map_monomial, _root_.map_one f]
    have mon : m * monomial x ((g i).coeff x) =
        HSMul.hSMul ((g i).coeff x) (monomial (marks a + x) (1 : K)) := by
      unfold m
      rw [monomial_mul_monomial, smul_monomial, smul_eq_mul, one_mul, mul_one]
    rw [<- mul_assoc, mon, smul_mul_assoc, map_smul, slot]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self c))

end MvPolynomial

namespace Matrix

variable {m n t : Type*} [Fintype m] [Fintype n] [Fintype t]
    {K : Type*} [Field K] [NumberField K]

/-- Compare the cost of every candidate global rank without
computing it. Smaller ranks may already fail a marked test. -/
def RankBarrier (A : Matrix m n (RingOfIntegers K)) (B : Matrix m t (RingOfIntegers K)) : Prop :=
  _root_.Exists fun places : Nat =>
  _root_.Exists fun J : Fin places -> Ideal (RingOfIntegers K) =>
  (forall a, (J a).IsMaximal) /\ Function.Injective J /\
  forall r : Nat, r <= Fintype.card m -> r <= Fintype.card n ->
  (forall a, (B.map (Ideal.Quotient.mk (J a))).rank <= r) ->
  (Finset.univ.prod fun w : InfinitePlace K =>
    (((Finset.univ.sum fun i => Finset.univ.sum fun j => w (A i j : K) ^ 2) /
      (r : Real)) ^ r) ^ w.mult) <
    (Finset.univ.prod fun a => (Ideal.absNorm (J a) : Real) ^
      (r - (A.map (Ideal.Quotient.mk (J a))).rank)) ^ 2

/-- The finite comparisons force a strict rank gain. -/
theorem rank_lt_of_barrier {A : Matrix m n (RingOfIntegers K)}
    {B : Matrix m t (RingOfIntegers K)} (h : RankBarrier A B) :
    (A.map (algebraMap (RingOfIntegers K) K)).rank <
      (B.map (algebraMap (RingOfIntegers K) K)).rank := by
  let f := algebraMap (RingOfIntegers K) K
  refine h.elim fun places hp => hp.elim fun J hJ => ?_
  let _ : forall a, (J a).IsMaximal := hJ.1
  apply lt_of_not_ge
  intro bound
  have inc (a : Fin places) : (B.map (Ideal.Quotient.mk (J a))).rank <= (A.map f).rank := by
    let _ := Ideal.Quotient.field (J a)
    exact (rank_specialize_le B f RingOfIntegers.coe_injective
      (Ideal.Quotient.mk (J a))).trans bound
  have cost := prod_absNorm_residue_rank_le A _ rfl J hJ.2.1
  exact (not_lt_of_ge cost)
    (hJ.2.2 _ (rank_le_card_height (A.map f)) (rank_le_card_width (A.map f)) inc)

variable {R : Type*} [CommRing R]

/-- Test a spread at number field points avoiding any one
prescribed nonzero element. Clear denominators after choosing
the point, independently for each matrix. -/
def AdelicGain (A : Matrix m n R) (B : Matrix m t R) : Prop :=
  forall z : R, Not (z = 0) ->
    _root_.Exists fun L : Type => _root_.Exists fun _hL : Field L =>
    _root_.Exists fun _hN : NumberField L => _root_.Exists fun q : RingHom R L =>
    Not (q z = 0) /\
    _root_.Exists fun U : Matrix m n (RingOfIntegers L) =>
    _root_.Exists fun W : Matrix m t (RingOfIntegers L) =>
    _root_.Exists fun c : L => _root_.Exists fun d : L =>
      Not (c = 0) /\ Not (d = 0) /\
      U.map (algebraMap (RingOfIntegers L) L) = HSMul.hSMul c (A.map q) /\
      W.map (algebraMap (RingOfIntegers L) L) = HSMul.hSMul d (B.map q) /\
      RankBarrier U W

/-- Only one nonzero maximal minor has to survive. The field
and finite places can depend on the element to be avoided. -/
theorem rank_lt_of_adelic_gain {E : Type*} [Field E] (A : Matrix m n R) (B : Matrix m t R)
    (f : RingHom R E) (hf : Function.Injective f) (gain : AdelicGain A B) :
    (A.map f).rank < (B.map f).rank := by
  classical
  refine (exists_rank_minor (A.map f)).elim fun i hi => hi.elim fun j hj => ?_
  let Z := A.submatrix i j
  have nz : Not (Z.det = 0) := by
    intro h
    have eq : f Z.det = ((A.map f).submatrix i j).det := f.map_det Z
    exact hj.2.2 (eq.symm.trans ((congrArg f h).trans (map_zero f)))
  refine (gain Z.det nz).elim fun L hl => hl.elim fun field hn => ?_
  let _ := field
  refine hn.elim fun nf hq => ?_
  let _ := nf
  refine hq.elim fun q h => h.2.elim fun U hu => hu.elim fun W hw => ?_
  refine hw.elim fun c hc => hc.elim fun d hd => ?_
  have test := rank_lt_of_barrier hd.2.2.2.2
  rw [hd.2.2.1, hd.2.2.2.1,
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd.1),
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd.2.1)] at test
  have keep : Not (((A.map q).submatrix i j).det = 0) := by
    have eq : q Z.det = ((A.map q).submatrix i j).det := q.map_det Z
    exact fun zero => h.1 (eq.trans zero)
  have sub := rank_submatrix_le (A.map q) i j
  rw [rank_of_det_ne_zero keep, Fintype.card_fin] at sub
  exact lt_of_le_of_lt sub (lt_of_lt_of_le test (rank_specialize_le B f hf q))

end Matrix

namespace MvPolynomial

variable {I X R K : Type*} [Fintype I] [CommRing R] [Field K]

/-- The set of translated shifts is chosen before specializing.
It may be different for each proposed certificate support. -/
def MarkedExcess (P : I -> MvPolynomial X R) (support : I -> Finset (Finsupp X Nat)) : Prop :=
  Exists fun s : I -> Finset (Finsupp X Nat) => Exists fun k : Nat =>
  Exists fun rows : Fin k -> Finsupp X Nat => Exists fun l : Nat =>
  Exists fun marks : Fin l -> Finsupp X Nat =>
  (forall a i x, Membership.mem (support i) x -> Membership.mem (s i) (marks a + x)) /\
  Matrix.AdelicGain (shiftMatrix P s rows) (markedMatrix P s rows marks)

/-- The excess rules out all unit certificates on this support. -/
theorem exclude_certificate {P : I -> MvPolynomial X R}
    (f : RingHom R K) (hf : Function.Injective f)
    {support : I -> Finset (Finsupp X Nat)} (h : MarkedExcess P support)
    (g : I -> MvPolynomial X K) (sub : forall i, (g i).support <= support i) :
    Not (Finset.univ.sum (fun i => g i * map f (P i)) = 1) := by
  intro eq
  refine h.elim fun s hs => hs.elim fun k hk => hk.elim fun rows hr => ?_
  refine hr.elim fun l hl => hl.elim fun marks hm => ?_
  have bound := marked_rank_of_certificate P f g eq s rows marks
    (fun a i x hx => hm.1 a i x (sub i hx))
  exact (not_lt_of_ge bound) (Matrix.rank_lt_of_adelic_gain _ _ f hf hm.2)

/-- Strict finite comparisons for every candidate support force a
common zero. No particular point or ideal needs to lift. -/
theorem exists_zero_of_marked_excess [Finite X]
    {E : Type*} [Field E] [Algebra K E] [IsAlgClosed E]
    (P : I -> MvPolynomial X R) (f : RingHom R K) (hf : Function.Injective f)
    (cost : forall support, MarkedExcess P support) :
    Exists fun x : X -> E => forall i,
      aeval x (map f (P i)) = 0 := by
  let J := Ideal.span (Set.range fun i => map f (P i))
  have proper : Not (J = Top.top) := by
    intro top
    have mem : Membership.mem J 1 := (Ideal.eq_top_iff_one J).mp top
    refine (Ideal.mem_span_range_iff_exists_fun.mp mem).elim fun g hg => ?_
    exact exclude_certificate f hf (cost (fun i => (g i).support)) g (fun _ => le_rfl) hg
  refine (Ideal.exists_le_maximal J proper).elim fun M hm => ?_
  refine (eq_vanishingIdeal_singleton_of_isMaximal E hm.1).elim fun x hx => ?_
  refine Exists.intro x fun i => ?_
  apply (mem_vanishingIdeal_singleton_iff x _).mp
  rw [<- hx]
  exact hm.2 (Ideal.subset_span (Set.mem_range_self i))

end MvPolynomial

namespace TensorInsertion

variable {R : Type*} [CommRing R]

-- Use the ordinary two-variable geometric sum from Mathlib.
local macro "twoGeomMul" : term =>
  return Lean.mkIdent (Lean.Name.mkSimple "geom_sum\u2082_mul")

/-- The rank-scaled reciprocal is polynomial before division,
so the observations can be made using ordinary tensor powers. -/
def reciprocalSum (t g : R) (N : Nat) : R :=
  (Finset.range N).sum fun i => t ^ i * (t - g) ^ (N - 1 - i)

/-- Cancel a common product even when it is not a scalar. -/
theorem reciprocalSum_mul (t g : R) (N : Nat) (nil : (t - g) ^ N = 0) :
    reciprocalSum t g N * g = t ^ N := by
  have h := twoGeomMul t (t - g) N
  rw [sub_sub_cancel, nil, sub_zero] at h
  exact h

variable {V : Type*} [AddCommGroup V] [Module Rat V] [Module.Finite Rat V]
    {m n : Type*} [Finite m] [Fintype n] {F : Type*} [Field F]
    [Algebra Rat R]

/-- The common factor belongs to the original ring. The new space
need only realize the mixed moments, with no lift of the individual
factors and no invertibility of the scalar in the residue field. -/
theorem mixed_rank (C : Matrix m n Int) (q : RingHom Int F)
    (measure : LinearMap (RingHom.id Rat) R Rat)
    (x : m -> R) (y : n -> R) (x0 y0 : R) (t : Rat) (N : Nat)
    (nz : Not (t = 0)) (nil : (algebraMap Rat R t - x0 * y0) ^ N = 0)
    (old : forall i j, measure (x i * y j) = (C i j : Rat))
    (v : n -> V) (read : m -> Module.Dual Rat V)
    (mixed : forall i j, read i (v j) = measure (x i * y0 * (x0 * y j) *
      reciprocalSum (algebraMap Rat R t) (x0 * y0) N)) :
    (C.map q).rank <= finrank Rat V := by
  have scaled (i : m) (j : n) : read i (v j) = t ^ N * (C i j : Rat) := by
    rw [mixed]
    let a := algebraMap Rat R t
    have eq : x i * y0 * (x0 * y j) * reciprocalSum a (x0 * y0) N =
        reciprocalSum a (x0 * y0) N * (x0 * y0) * (x i * y j) := by ring
    rw [eq, reciprocalSum_mul a _ N nil]
    unfold a
    rw [<- map_pow, <- Algebra.smul_def, map_smul, smul_eq_mul, old]
  apply Matrix.rank_specialize_le_finrank C (algebraMap Int Rat)
    (FaithfulSMul.algebraMap_injective Int Rat) q (LinearMap.pi read)
  intro j
  refine LinearMap.mem_range.mpr (Exists.intro (HSMul.hSMul (Inv.inv (t ^ N)) (v j)) ?_)
  funext i
  change read i _ = algebraMap Int Rat (C i j)
  rw [map_smul, smul_eq_mul, scaled, <- mul_assoc,
    (isUnit_iff_ne_zero.mpr (pow_ne_zero N nz)).inv_mul_cancel, one_mul]
  simp

section Recovery

variable {E : Nat -> Type*}
    [forall j, AddCommGroup (E j)] [forall j, Module Rat (E j)]
    [forall j, Module.Finite Rat (E j)] (T : forall j, Module.End Rat (E j))
    (base : finrank Rat (E 0) <= 1)
    (u v : forall j, LinearMap (RingHom.id Rat) (E (j + 1)) (E j))
    (joint : forall j, Function.Injective ((u j).prod (v j)))
    (left : forall j x, u j (T (j + 1) x) = T j (u j x))
    (right : forall j x, v j (T (j + 1) x) = u j x + T j (v j x))

variable {L : Type*} [AddCommGroup L] [Module Rat L]

include base joint left right in
/-- Combine the finite-place cost, a chart realizing mixed
readings, and the insertion test. Neither a chart point nor a
dimension bound for A is assumed. -/
theorem pair_span_of_cost {S k I X : Type*}
    [CommRing S] [Field k] [IsAlgClosed k] [Fintype I] [Finite X]
    (H Z : Submodule Rat L) (A : Submodule Rat V)
    (pair : LinearMap (RingHom.id Rat) V (Module.Dual Rat V)) (sep : Function.Injective pair)
    (cut : A -> A -> L) (b : Nat)
    (nonempty : 0 < finrank Rat V)
    (C : Matrix m n Int) (q : RingHom Int F)
    (enough : 3 * finrank Rat V <= 4 * (C.map q).rank)
    (measure : LinearMap (RingHom.id Rat) R Rat)
    (x : m -> R) (y : n -> R) (x0 y0 : R) (t : Rat) (N : Nat)
    (nz : Not (t = 0)) (nil : (algebraMap Rat R t - x0 * y0) ^ N = 0)
    (old : forall i j, measure (x i * y j) = (C i j : Rat))
    (P : I -> MvPolynomial X S) (f : RingHom S k) (hf : Function.Injective f)
    (cost : forall support, MvPolynomial.MarkedExcess P support)
    (chart : forall z : X -> k,
      (forall i, MvPolynomial.aeval z (MvPolynomial.map f (P i)) = 0) ->
      Exists fun col : n -> A => Exists fun obs : m -> Module.Dual Rat A =>
        forall i j, obs i (col j) = measure (x i * y0 * (x0 * y j) *
          reciprocalSum (algebraMap Rat R t) (x0 * y0) N))
    (insertions : forall f : Module.Dual Rat L, Z <= LinearMap.ker f ->
      Not (H <= LinearMap.ker f) ->
      Exists fun D : Module.End Rat V => Exists fun w : Nat -> Nat =>
      Exists fun read : forall j : Fin (2 * b + 1),
        Fin ((2 * b).choose j.val * w (2 * b - j.val)) -> LinearMap (RingHom.id Rat) V (E j.val) =>
      finrank Rat V = mass (2 * b) w /\
      mass (2 * b + 1) w <= b * finrank Rat V /\
      (forall a c : A, pair (D a) c = f (cut a c)) /\
      (forall x y, (forall j i, read j i x = read j i y) -> x = y) /\
      (forall j i x, read j i (D x) = T j.val (read j i x))) :
    H <= Max.max Z (Submodule.span Rat (Set.range fun z : Prod A A => cut z.1 z.2)) := by
  refine (MvPolynomial.exists_zero_of_marked_excess (E := k) P f hf cost).elim fun z hz => ?_
  refine (chart z hz).elim fun col hc => hc.elim fun obs hobs => ?_
  have dim := mixed_rank C q measure x y x0 y0 t N nz nil old col obs hobs
  exact pair_span T base u v joint left right H Z A pair sep cut b nonempty
    (enough.trans (Nat.mul_le_mul_left 4 dim)) insertions

end Recovery

end TensorInsertion

end
