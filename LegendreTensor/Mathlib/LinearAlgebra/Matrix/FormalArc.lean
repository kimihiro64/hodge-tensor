/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.CliffordRecovery
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Integrating a tangent representation at a scalar point

A matrix-valued tangent to a formally smooth commutative algebra
extends to a power series representation exactly when its values
commute. The second coefficient detects every failure. In characteristic
zero the obstruction cannot be absorbed by scalar changes of the product.
-/

set_option autoImplicit false

open PowerSeries
namespace Algebra
noncomputable section

local macro "liftComplete" : term =>
  return Lean.mkIdent (Lean.Name.str
    `Algebra.FormallySmooth "exists_mk\u2090_comp_eq_of_isAdicComplete")

local macro "quotMap" : term =>
  return Lean.mkIdent (Lean.Name.str `Ideal.Quotient "mk\u2090")

variable {K A R : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Adic completeness persists on passing to the squared ideal. -/
theorem complete_square (I : Ideal A) [IsAdicComplete I A] :
    IsAdicComplete (I ^ 2) A where
  haus' x hx := by
    apply IsHausdorff.haus (I := I) (by infer_instance) x
    intro n
    apply SModEq.mono _ (hx n)
    rw [<- pow_mul]
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))
  prec' f hf := by
    have c : forall {m n : Nat}, m <= n ->
        SModEq (HSMul.hSMul (I ^ m) (Top.top : Submodule A A)) (f m) (f n) := by
      intro m n h
      apply SModEq.mono _ (hf h)
      rw [<- pow_mul]
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))
    refine Exists.elim (IsPrecomplete.prec (I := I) (by infer_instance) c) (fun z hz => ?_)
    refine Exists.intro z (fun n => ?_)
    exact (hf (show n <= 2 * n from by omega)).trans (by rw [<- pow_mul]; exact hz (2 * n))

variable (x : AlgHom K A K)

/-- Multiplication of coefficients in degrees zero and one. -/
def IsPointTangent [Ring R] [Algebra K R] (D : LinearMap (RingHom.id K) A R) : Prop :=
  forall a b, D (a * b) = HSMul.hSMul (x a) (D b) + HSMul.hSMul (x b) (D a)

/-- A representation to all orders with scalar constant coefficient. -/
def HasPointArc [Ring R] [Algebra K R] (D : LinearMap (RingHom.id K) A R) : Prop :=
  Exists fun F : AlgHom K A (PowerSeries R) =>
    forall a, coeff 0 (F a) = algebraMap K R (x a) /\ coeff 1 (F a) = D a

theorem tangent_one [Ring R] [Algebra K R] (D : LinearMap (RingHom.id K) A R)
    (h : IsPointTangent x D) : D 1 = 0 := by
  have e := h 1 1
  rw [one_mul, map_one x, one_smul, left_eq_add] at e
  exact e

/-- A point tangent gives a genuine representation over the dual numbers. -/
def pointJet [Ring R] [Algebra K R] (D : LinearMap (RingHom.id K) A R)
    (h : IsPointTangent x D) : AlgHom K A (DualNumber R) where
  toFun a := (algebraMap K R (x a), D a)
  map_zero' := TrivSqZeroExt.ext (by change algebraMap K R (x 0) = 0; simp) (map_zero D)
  map_one' := TrivSqZeroExt.ext (by change algebraMap K R (x 1) = 1; simp) (tangent_one x D h)
  map_add' a b := TrivSqZeroExt.ext
    (by change algebraMap K R (x (a + b)) = _; rw [map_add, map_add]; rfl) (map_add D a b)
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    next => change algebraMap K R (x (a * b)) = _; rw [map_mul, map_mul]; rfl
    next =>
      change D (a * b) = algebraMap K R (x a) * D b + D a * algebraMap K R (x b)
      rw [h, Algebra.smul_def, Algebra.smul_def, Algebra.commutes (x b)]
  commutes' c := by
    apply TrivSqZeroExt.ext
    next => change algebraMap K R (x (algebraMap K A c)) = algebraMap K R c
            rw [x.commutes, Algebra.algebraMap_self_apply]
    next => change D (algebraMap K A c) = 0
            rw [Algebra.algebraMap_eq_smul_one, map_smul, tangent_one x D h, smul_zero]

private theorem jet_product {S : Type*} [CommRing S] (u v a b t : S) (t2 : t * t = 0) :
    u * v + (u * b + v * a) * t = (u + a * t) * (v + b * t) := by
  rw [add_mul, mul_add, add_mul, add_mul, mul_mul_mul_comm a t b t,
    t2, mul_zero, add_zero, mul_assoc u b t, mul_assoc v a t, mul_comm (a * t) v]
  abel

/-- First-order data with commutative values extend through all orders. -/
theorem pointArc_commRing [CommRing R] [Algebra K R] [FormallySmooth K A]
    (D : LinearMap (RingHom.id K) A R) (h : IsPointTangent x D) :
    HasPointArc x D := by
  let I : Ideal (PowerSeries R) := Ideal.span {X}
  let J := I ^ 2
  let q := quotMap K J
  let P (a : A) : PowerSeries R := C (algebraMap K R (x a)) + C (D a) * X
  have one := tangent_one x D h
  have cv (c : K) : D (algebraMap K A c) = 0 := by
    rw [algebraMap_eq_smul_one, map_smul, one, smul_zero]
  have qX : q (X : PowerSeries R) * q X = 0 := by
    rw [<- map_mul, <- sq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (by rw [show J = Ideal.span {X ^ 2} by exact Ideal.span_singleton_pow _ _]
          exact Ideal.subset_span (Set.mem_singleton _))
  let f : AlgHom K A (HasQuotient.Quotient (PowerSeries R) J) :=
    { toFun := fun a => q (P a)
      map_zero' := by simp [P]
      map_one' := by simp [P, one]
      map_add' := by
        intro a b
        simp only [P, map_add, add_mul]
        abel
      map_mul' := by
        intro a b
        simp only [P, h a b, Algebra.smul_def, map_mul, map_add]
        exact jet_product _ _ _ _ _ qX
      commutes' := by
        intro c
        simp only [P, cv, map_zero, zero_mul, add_zero, AlgHom.commutes]
        rw [Algebra.algebraMap_self_apply, <- q.commutes]
        congr 1
        exact (IsScalarTower.algebraMap_apply K R (PowerSeries R) c).symm }
  let _ : IsAdicComplete J (PowerSeries R) := complete_square I
  refine Exists.elim (liftComplete f) (fun F eq => Exists.intro F (fun a => ?_))
  have rel : q (F a) = q (P a) := DFunLike.congr_fun eq a
  have mem : Membership.mem J (F a - P a) := Ideal.Quotient.eq.mp rel
  rw [show J = Ideal.span {X ^ 2} by exact Ideal.span_singleton_pow _ _,
    Ideal.mem_span_singleton, X_pow_dvd_iff] at mem
  have c0 := mem 0 (by decide)
  have c1 := mem 1 (by decide)
  rw [map_sub, sub_eq_zero] at c0 c1
  refine And.intro (c0.trans ?_) (c1.trans ?_)
  next => simp [P]
  next => simp [P, coeff_C]

/-- Commutativity is only needed in the subalgebra generated by the tangent. -/
theorem pointArc_of_commute [Ring R] [Algebra K R] [FormallySmooth K A]
    (D : LinearMap (RingHom.id K) A R) (h : IsPointTangent x D)
    (hc : forall a b, Commute (D a) (D b)) : HasPointArc x D := by
  let S := Algebra.adjoin K (Set.range D)
  let _ : IsMulCommutative S := by
    apply Algebra.isMulCommutative_adjoin
    intro a ha b hb _
    refine Exists.elim ha (fun u hu => Exists.elim hb (fun v hv => ?_))
    rw [<- hu, <- hv]
    exact hc u v
  let _ : CommRing S := { (inferInstance : Ring S) with
    mul_comm := isMulCommutative_iff.mp (by infer_instance) }
  let E : LinearMap (RingHom.id K) A S :=
    { toFun := fun a => Subtype.mk (D a) (Algebra.subset_adjoin (Set.mem_range_self a))
      map_add' := fun a b => Subtype.ext (map_add D a b)
      map_smul' := fun c a => Subtype.ext (map_smul D c a) }
  have hE : IsPointTangent x E := by
    intro a b
    exact Subtype.ext (h a b)
  refine Exists.elim (pointArc_commRing x E hE) (fun F hF => ?_)
  refine Exists.intro ((mapAlgHom S.val).comp F) (fun a => ?_)
  simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map, (hF a).1, (hF a).2]
  exact And.intro (S.val.commutes (x a)) rfl

/-- Extract the equation in degree two with its common second coefficient. -/
theorem pointArc_second [Ring R] [Algebra K R]
    (D : LinearMap (RingHom.id K) A R) (h : HasPointArc x D) :
    Exists fun Q : A -> R => forall a b,
      Q (a * b) = HSMul.hSMul (x a) (Q b) + D a * D b + HSMul.hSMul (x b) (Q a) := by
  refine Exists.elim h (fun F hF => Exists.intro (fun a => coeff 2 (F a)) ?_)
  intro a b
  have anti : Finset.antidiagonal 2 = ({(0,2), (1,1), (2,0)} : Finset (Prod Nat Nat)) := by
    decide
  dsimp only
  rw [map_mul, coeff_mul, anti]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only
  rw [(hF a).1, (hF a).2, (hF b).1, (hF b).2, Algebra.smul_def, Algebra.smul_def,
    Algebra.commutes (x b), add_assoc]

/-- The alternating part of the multiplication equation is independent of
the second coefficient, even with a scalar correction to the product. -/
theorem second_scalar_obstruction [Ring R] [Algebra K R]
    (D : LinearMap (RingHom.id K) A R) (Q : A -> R) (w : A -> A -> K)
    (eqn : forall a b,
      Q (a * b) + algebraMap K R (w a b) =
        HSMul.hSMul (x a) (Q b) + D a * D b + HSMul.hSMul (x b) (Q a))
    (a b : A) : algebraMap K R (w a b - w b a) = D a * D b - D b * D a := by
  rw [map_sub]
  have e : Q (a * b) + algebraMap K R (w a b) - (Q (a * b) + algebraMap K R (w b a)) =
      D a * D b - D b * D a := by
    rw [eqn a b, mul_comm a b, eqn b a]
    abel
  rw [add_sub_add_left_eq_sub] at e
  exact e

/-- Commutativity of every pair of values is necessary and sufficient
for one compatible lift through every order. -/
theorem hasPointArc_iff [Ring R] [Algebra K R] [FormallySmooth K A]
    (D : LinearMap (RingHom.id K) A R) (h : IsPointTangent x D) :
    HasPointArc x D <-> forall a b, Commute (D a) (D b) := by
  refine Iff.intro (fun arc => ?_) (pointArc_of_commute x D h)
  refine Exists.elim (pointArc_second x D arc) (fun Q hQ a b => ?_)
  have e := second_scalar_obstruction x D Q (fun _ _ => 0)
    (fun s t => by rw [map_zero, add_zero, hQ]) a b
  rw [sub_zero, map_zero] at e
  exact sub_eq_zero.mp e.symm

section Matrix

open Matrix Module
variable {F n B : Type*} [Field F] [CharZero F] [Fintype n] [DecidableEq n]
    [Nonempty n] [CommRing B] [Algebra F B] (y : AlgHom F B F)

/-- On a scalar representation, every commutator has trace zero.
The rank of scalar evaluation equals the rank after taking the trace.
The trace argument is therefore exact on this image. -/
theorem scalar_commutator_iff (U V : Matrix n n F) :
    Membership.mem (LinearMap.range (Algebra.linearMap F (Matrix n n F)))
      (U * V - V * U) <-> Commute U V := by
  let ev := Algebra.linearMap F (Matrix n n F)
  let tr := traceLinearMap n F F
  have inj : Function.Injective (tr.comp ev) := by
    intro a b eq
    change trace (algebraMap F (Matrix n n F) a) =
      trace (algebraMap F (Matrix n n F) b) at eq
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      trace_smul, trace_smul, trace_one, smul_eq_mul, smul_eq_mul] at eq
    have nz : Not ((Fintype.card n : F) = 0) := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    apply sub_eq_zero.mp
    have zero : (a - b) * (Fintype.card n : F) = 0 := by rw [sub_mul, eq, sub_self]
    exact (mul_eq_zero.mp zero).resolve_right nz
  have cap : finrank F (LinearMap.ker (tr.comp ev)) <= 0 := by
    rw [LinearMap.ker_eq_bot.mpr inj, finrank_bot]
  have traceZero : tr (U * V - V * U) = 0 := by
    change trace (U * V - V * U) = 0
    rw [trace_sub, trace_mul_comm, sub_self]
  refine Iff.intro (fun mem => ?_) (fun h => ?_)
  next =>
    exact sub_eq_zero.mp (LinearMap.trace_zero_of_mem_range ev tr 0 cap
      (by rw [add_zero]; exact LinearMap.finrank_range_le ev) _ mem traceZero)
  next =>
    rw [h.eq, sub_self]
    exact Submodule.zero_mem _

/-- Even allowing an arbitrary scalar change of each product in degree
two cannot enlarge the set of integrable tangents. -/
theorem matrix_arc_iff_scalar_correction [FormallySmooth F B]
    (D : LinearMap (RingHom.id F) B (Matrix n n F)) (h : IsPointTangent y D) :
    HasPointArc y D <-> Exists fun Q : B -> Matrix n n F => Exists fun w : B -> B -> F =>
      forall a b, Q (a * b) + algebraMap F (Matrix n n F) (w a b) =
        HSMul.hSMul (y a) (Q b) + D a * D b + HSMul.hSMul (y b) (Q a) := by
  refine Iff.intro (fun arc => ?_) (fun sol => ?_)
  next =>
    refine Exists.elim (pointArc_second y D arc) (fun Q eq => ?_)
    exact Exists.intro Q (Exists.intro (fun _ _ => 0) (fun a b => by
      rw [map_zero, add_zero, eq]))
  next =>
    refine Exists.elim sol (fun Q hQ => Exists.elim hQ (fun w eq => ?_))
    apply pointArc_of_commute y D h
    intro a b
    apply (scalar_commutator_iff (D a) (D b)).mp
    exact Exists.intro (w a b - w b a) (second_scalar_obstruction y D Q w eq a b)
end Matrix

section Test

open Matrix
variable {F B : Type*} [Field F] [CommRing B] [Algebra F B] (y : AlgHom F B F)

/-- Inserting a matrix unit into the trace tests detects every obstruction
to integration. The testing matrices belong to the endomorphisms of the
scalar special fibre. -/
theorem matrix_arc_iff_insertions [FormallySmooth F B]
    {m : Type*} [Fintype m] [DecidableEq m]
    (D : LinearMap (RingHom.id F) B (Matrix m m F)) (h : IsPointTangent y D) :
    HasPointArc y D <-> forall a b i j,
      trace (single i j 1 * (D a * D b - D b * D a)) = 0 := by
  rw [hasPointArc_iff y D h]
  refine Iff.intro (fun hc a b i j => ?_) (fun test a b => ?_)
  next => rw [(hc a b).eq, sub_self, mul_zero, trace_zero]
  next =>
    change D a * D b = D b * D a
    apply sub_eq_zero.mp
    apply Matrix.ext
    intro i j
    simpa only [trace_single_mul, one_smul, Matrix.zero_apply] using test a b j i

/-- Every endomorphism extending to the first order representation
pairs trivially with the alternating second-order obstruction. -/
theorem trace_pointJet_commutator {m : Type*} [Fintype m] [DecidableEq m]
    (D : LinearMap (RingHom.id F) B (Matrix m m F)) (h : IsPointTangent y D)
    (T : DualNumber (Matrix m m F)) (lift : forall c, Commute T (pointJet y D h c))
    (a b : B) : trace (T.fst * (D a * D b - D b * D a)) = 0 := by
  have e := congrArg TrivSqZeroExt.snd (lift a).eq
  rw [DualNumber.snd_mul, DualNumber.snd_mul] at e
  change T.fst * D a + T.snd * algebraMap F (Matrix m m F) (y a) =
    algebraMap F (Matrix m m F) (y a) * T.snd + D a * T.fst at e
  rw [Algebra.commutes (y a), add_comm _ (D a * T.fst)] at e
  have commute := add_right_cancel e
  rw [mul_sub, trace_sub, <- Matrix.mul_assoc, commute, Matrix.mul_assoc,
    trace_mul_comm (D a), Matrix.mul_assoc, sub_self]

private theorem mul_upper3 (u v w z : F) :
    (single (0 : Fin 3) 1 u + single 1 2 v : Matrix (Fin 3) (Fin 3) F) *
    (single 0 1 w + single 1 2 z) = single 0 2 (u * z) := by
  rw [add_mul, mul_add, mul_add, single_mul_single_of_ne _ _ _ _ (by decide),
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ (by decide),
    single_mul_single_of_ne _ _ _ _ (by decide), zero_add, zero_add, add_zero]

private theorem upper3_mul (v u w : F) :
    (single (0 : Fin 3) 2 v : Matrix (Fin 3) (Fin 3) F) *
    (single 0 1 u + single 1 2 w) = 0 := by
  rw [mul_add, single_mul_single_of_ne _ _ _ _ (by decide),
    single_mul_single_of_ne _ _ _ _ (by decide), zero_add]

/-- Two independent tangent directions produce a tangent of multiplicity
three. Every nonempty word has zero trace, yet the commutator is detected
by one extra endomorphism and rules out even a corrected second step. -/
theorem trace_invisible_tangent [CharZero F] [FormallySmooth F B]
    (u v : LinearMap (RingHom.id F) B F) (hu : IsPointTangent y u)
    (hv : IsPointTangent y v) (a b : B) (ne : Not (u a * v b = u b * v a)) :
    Exists fun D : LinearMap (RingHom.id F) B (Matrix (Fin 3) (Fin 3) F) =>
      IsPointTangent y D /\
      (forall c : B, forall l : List B, trace (D c * (l.map D).prod) = 0) /\
      (trace (single 2 0 1 * (D a * D b - D b * D a)) = u a * v b - u b * v a /\
        Not (trace (single 2 0 1 * (D a * D b - D b * D a)) = 0)) /\
      Not (Membership.mem (LinearMap.range (Algebra.linearMap F (Matrix (Fin 3) (Fin 3) F)))
        (D a * D b - D b * D a)) /\
      Not (HasPointArc y D) /\
      Not (Exists fun Q : B -> Matrix (Fin 3) (Fin 3) F => Exists fun w : B -> B -> F =>
        forall s t, Q (s * t) + algebraMap F (Matrix (Fin 3) (Fin 3) F) (w s t) =
          HSMul.hSMul (y s) (Q t) + D s * D t + HSMul.hSMul (y t) (Q s)) := by
  let D : LinearMap (RingHom.id F) B (Matrix (Fin 3) (Fin 3) F) :=
    { toFun := fun c => single 0 1 (u c) + single 1 2 (v c)
      map_add' := by
        intro c d
        simp only [map_add, single_add]
        abel
      map_smul' := by
        intro s c
        simp only [map_smul, RingHom.id_apply, smul_add, smul_single] }
  have tan : IsPointTangent y D := by
    intro s t
    change (single 0 1 (u (s * t)) + single 1 2 (v (s * t)) : Matrix (Fin 3) (Fin 3) F) = _
    rw [hu, hv]
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk, single_add, smul_add, smul_single]
    abel
  have prod (s t : B) : D s * D t = single 0 2 (u s * v t) :=
    mul_upper3 _ _ _ _
  have reading : trace (single 2 0 1 * (D a * D b - D b * D a)) =
      u a * v b - u b * v a := by
    rw [prod, prod, mul_sub, single_mul_single_same, single_mul_single_same, one_mul,
      one_mul, trace_sub, trace_single_eq_same, trace_single_eq_same]
  have detect : Not (trace (single 2 0 1 * (D a * D b - D b * D a)) = 0) :=
    fun h => ne (sub_eq_zero.mp (reading.symm.trans h))
  have nc : Not (Commute (D a) (D b)) := by
    intro e
    apply detect
    rw [e.eq, sub_self, mul_zero, trace_zero]
  have block : Not (HasPointArc y D) :=
    fun h => detect ((matrix_arc_iff_insertions y D tan).mp h a b 2 0)
  refine Exists.intro D (And.intro tan (And.intro ?_ (And.intro (And.intro reading detect)
    (And.intro (fun m => nc ((scalar_commutator_iff (D a) (D b)).mp m))
      (And.intro block (fun s => block ((matrix_arc_iff_scalar_correction y D tan).mpr s)))))))
  intro c l
  cases l with
  | nil =>
    rw [List.map_nil, List.prod_nil, mul_one]
    change trace (single 0 1 (u c) + single 1 2 (v c) : Matrix (Fin 3) (Fin 3) F) = 0
    rw [trace_add, trace_single_eq_of_ne _ _ _ (by decide),
      trace_single_eq_of_ne _ _ _ (by decide), zero_add]
  | cons d l =>
    rw [List.map_cons, List.prod_cons, <- Matrix.mul_assoc, prod]
    cases l with
    | nil =>
      rw [List.map_nil, List.prod_nil, mul_one, trace_single_eq_of_ne _ _ _ (by decide)]
    | cons e l =>
      have annihilate : single 0 2 (u c * v d) * D e = 0 := upper3_mul _ _ _
      rw [List.map_cons, List.prod_cons, <- Matrix.mul_assoc, annihilate, zero_mul, trace_zero]

/-- The determinant test on scalar tangents implies integration at every
finite multiplicity. It suffices to apply the test to entries with the
same summation index. -/
theorem pointArc_of_tangent_minors [FormallySmooth F B]
    (minor : forall u v : LinearMap (RingHom.id F) B F,
      IsPointTangent y u -> IsPointTangent y v -> forall a b, u a * v b = u b * v a)
    {m : Type*} [Fintype m] [DecidableEq m]
    (D : LinearMap (RingHom.id F) B (Matrix m m F)) (tan : IsPointTangent y D) :
    HasPointArc y D := by
  let entry (i j : m) : LinearMap (RingHom.id F) B F :=
    { toFun := fun a => D a i j
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl }
  have deriv (i j : m) : IsPointTangent y (entry i j) := by
    intro a b
    change D (a * b) i j = _
    rw [tan]
    rfl
  apply pointArc_of_commute y D tan
  intro a b
  change D a * D b = D b * D a
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun k _ => minor _ _ (deriv i k) (deriv k j) a b)

/-- At any point of a formally smooth algebra in characteristic zero,
universal integrability at all matrix sizes is decided at size three.
Even restricting that test to vanishing traces of all nonempty words
gives the same criterion. -/
theorem all_pointArcs_iff_three [CharZero F] [FormallySmooth F B] :
    (forall (m : Nat) (D : LinearMap (RingHom.id F) B (Matrix (Fin m) (Fin m) F)),
      IsPointTangent y D -> HasPointArc y D) <->
    (forall D : LinearMap (RingHom.id F) B (Matrix (Fin 3) (Fin 3) F),
      IsPointTangent y D ->
      (forall c : B, forall l : List B, trace (D c * (l.map D).prod) = 0) ->
      HasPointArc y D) := by
  refine Iff.intro (fun h D tan _ => h 3 D tan) (fun h m D tan => ?_)
  refine pointArc_of_tangent_minors y ?_ D tan
  intro u v hu hv a b
  by_contra ne
  exact Exists.elim (trace_invisible_tangent y u v hu hv a b ne)
    (fun T ht => ht.2.2.2.2.1 (h T ht.1 ht.2.1))

/-- For a polynomial algebra with two different coordinates the invisible
case occurs at every rational point, in any ambient dimension. -/
theorem polynomial_trace_failure [CharZero F] {s : Type*} (z : s -> F)
    (i j : s) (ij : Not (i = j)) :
    Exists fun D : LinearMap (RingHom.id F) (MvPolynomial s F) (Matrix (Fin 3) (Fin 3) F) =>
      IsPointTangent (MvPolynomial.aeval z) D /\
      (forall c, forall l, trace (D c * (List.map D l).prod) = 0) /\
      trace (single 2 0 1 * (D (MvPolynomial.X i) * D (MvPolynomial.X j) -
        D (MvPolynomial.X j) * D (MvPolynomial.X i))) = 1 /\
      Not (HasPointArc (MvPolynomial.aeval z) D) /\
      Exists fun jet : AlgHom F (MvPolynomial s F) (DualNumber (Matrix (Fin 3) (Fin 3) F)) =>
        (forall c, (jet c).fst = algebraMap F _ (MvPolynomial.aeval z c) /\
          (jet c).snd = D c) /\
        forall T, (forall c, Commute T (jet c)) -> forall a b,
          trace (T.fst * (D a * D b - D b * D a)) = 0 := by
  let x : AlgHom F (MvPolynomial s F) F := MvPolynomial.aeval z
  let d (k : s) := x.toLinearMap.comp (MvPolynomial.pderiv k).toLinearMap
  have deriv (k : s) : IsPointTangent x (d k) := by
    intro a b
    change x (MvPolynomial.pderiv k (a * b)) =
      x a * x (MvPolynomial.pderiv k b) + x b * x (MvPolynomial.pderiv k a)
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, mul_comm _ (x b), add_comm]
  have det : d i (MvPolynomial.X i) * d j (MvPolynomial.X j) -
      d i (MvPolynomial.X j) * d j (MvPolynomial.X i) = 1 := by
    change x (MvPolynomial.pderiv i (MvPolynomial.X i)) *
      x (MvPolynomial.pderiv j (MvPolynomial.X j)) -
      x (MvPolynomial.pderiv i (MvPolynomial.X j)) *
      x (MvPolynomial.pderiv j (MvPolynomial.X i)) = 1
    rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne ij, map_one, map_zero, mul_one, mul_zero, sub_zero]
  have ne : Not (d i (MvPolynomial.X i) * d j (MvPolynomial.X j) =
      d i (MvPolynomial.X j) * d j (MvPolynomial.X i)) := by
    intro eq
    exact one_ne_zero (det.symm.trans (sub_eq_zero.mpr eq))
  refine Exists.elim (trace_invisible_tangent x (d i) (d j) (deriv i) (deriv j)
    (MvPolynomial.X i) (MvPolynomial.X j) ne) (fun D h => ?_)
  exact Exists.intro D (And.intro h.1 (And.intro h.2.1
    (And.intro (h.2.2.1.1.trans det) (And.intro h.2.2.2.2.1
      (Exists.intro (pointJet x D h.1) (And.intro (fun _ => And.intro rfl rfl)
        (trace_pointJet_commutator x D h.1)))))))

end Test
end
end Algebra
