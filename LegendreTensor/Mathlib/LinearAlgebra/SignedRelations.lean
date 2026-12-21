/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Detecting relations and lifting them through a family of operators

On a finite list of nonzero columns over an ordered field, a functional
detects a relation exactly when it detects one obtained from a row by
using a positive weight at one coordinate and a common negative weight
everywhere else. For arbitrary strictly positive weights the minimum
squared residual computes the pairing with a specific relation. A
second relation gives an independent lower bound on that minimum.

For a family of operators summing to zero, two joint ranks determine
whether every relation between their images has a common lift.
-/

set_option autoImplicit false

open Module

namespace LinearMap

variable {K V I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [Fintype I]

/-- Represent a functional on a subspace by a vector in the same subspace. -/
theorem exists_dot_on_subspace (S : Submodule K (I -> K)) (f : Dual K (I -> K)) :
    Exists fun y : I -> K => And (Membership.mem S y)
      (forall x, Membership.mem S x -> dotProduct y x = f x) := by
  let G : LinearMap (RingHom.id K) S (Dual K S) :=
    { toFun := fun x =>
        { toFun := fun y => dotProduct x.val y.val
          map_add' := fun _ _ => dotProduct_add _ _ _
          map_smul' := fun _ _ => dotProduct_smul _ x.val _ }
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro c
        exact add_dotProduct a.val b.val c.val
      map_smul' := by
        intro r a
        apply LinearMap.ext
        intro c
        exact smul_dotProduct r a.val c.val }
  have inj : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    have hz : dotProduct a.val a.val = 0 := LinearMap.congr_fun ha a
    exact Subtype.ext (dotProduct_self_eq_zero.mp hz)
  let e := LinearEquiv.ofInjectiveOfFinrankEq G inj Subspace.dual_finrank_eq.symm
  refine Exists.elim (e.surjective (f.domRestrict S)) (fun y hy => ?_)
  refine Exists.intro y.val (And.intro y.property ?_)
  intro x hx
  exact LinearMap.congr_fun hy (Subtype.mk x hx)

/-- Some coordinate has a projection to the relation space with nonzero pairing. -/
theorem exists_detected_projection (S : Submodule K (I -> K)) (p : Dual K (I -> K))
    (det : Exists fun x => And (Membership.mem S x) (Not (p x = 0))) :
    Exists fun i : I => Exists fun b : I -> K => And (Membership.mem S b)
      (And (Not (p b = 0)) (forall x, Membership.mem S x -> dotProduct b x = x i)) := by
  refine Exists.elim (exists_dot_on_subspace S p) (fun y hy => ?_)
  have some : Exists fun i => Not (y i = 0) := by
    by_contra! he
    have yz : y = 0 := funext he
    refine Exists.elim det (fun x hx => hx.2 ?_)
    rw [<- hy.2 x hx.1, yz, zero_dotProduct]
  refine Exists.elim some (fun i hi => ?_)
  refine Exists.elim (exists_dot_on_subspace S (LinearMap.proj i)) (fun b hb => ?_)
  refine Exists.intro i (Exists.intro b (And.intro hb.1 (And.intro ?_ hb.2)))
  rw [<- hy.2 b hb.1, dotProduct_comm, hb.2 y hy.1]
  exact hi

variable [DecidableEq I]

/-- One distinguished coordinate receives a positive weight when 0 < a < 1.
The other coordinates then all receive the same negative weight. -/
def signedRow (D : LinearMap (RingHom.id K) (I -> K) V) (w : Dual K V)
    (i : I) (a : K) : I -> K :=
  fun j => (if j = i then a else a - 1) * w (D (Pi.single j 1))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Lift the complement of the projected coordinate to a functional on the columns. -/
theorem exists_complement_row (D : LinearMap (RingHom.id K) (I -> K) V)
    {i : I} {b : I -> K}
    (proj : forall x, Membership.mem D.ker x -> dotProduct b x = x i) :
    Exists fun w : Dual K V => forall j,
      w (D (Pi.single j 1)) = (Pi.single i 1 - b : I -> K) j := by
  let u : I -> K := Pi.single i 1 - b
  let f : Dual K (I -> K) :=
    { toFun := fun x => dotProduct u x
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have mem : Membership.mem D.dualMap.range f := by
    rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    change dotProduct (Pi.single i 1 - b) x = 0
    rw [sub_dotProduct, single_dotProduct, one_mul, proj x hx, sub_self]
  refine Exists.elim (mem_range.mp mem) (fun w hw => Exists.intro w ?_)
  intro j
  change D.dualMap w (Pi.single j 1) = u j
  rw [hw]
  exact dotProduct_single_one _ _

omit [DecidableEq I] in
/-- Positivity of the coordinate form on nonzero vectors. -/
theorem dot_self_pos_of_ne_zero {x : I -> K} (hx : Not (x = 0)) :
    0 < dotProduct x x := by
  have nonneg : 0 <= dotProduct x x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  exact lt_of_le_of_ne nonneg (fun e => hx (dotProduct_self_eq_zero.mp e.symm))

omit [Fintype I] in
/-- Any detected relation among nonzero columns can be detected using just one
row and two opposite weights, with only one positive coordinate weight. -/
theorem exists_relation_iff_signedRow [Finite I]
    (D : LinearMap (RingHom.id K) (I -> K) V)
    (p : Dual K (I -> K)) (nz : forall i, Not (D (Pi.single i 1) = 0)) :
    (Exists fun x => And (Membership.mem D.ker x) (Not (p x = 0))) <->
      Exists fun i => Exists fun a : K => Exists fun w : Dual K V =>
        And (0 < a) (And (a < 1)
          (And (D (signedRow D w i a) = 0) (Not (p (signedRow D w i a) = 0)))) := by
  let _ := Fintype.ofFinite I
  constructor
  case mp =>
    intro h
    refine Exists.elim (exists_detected_projection D.ker p h) (fun i hi => ?_)
    refine Exists.elim hi (fun b hb => ?_)
    have bp : Not (b = 0) := fun eq => hb.2.1 (by rw [eq, map_zero])
    have pos := dot_self_pos_of_ne_zero bp
    rw [hb.2.2 b hb.1] at pos
    have ub : Not (Pi.single i 1 - b = 0) := by
      intro hzero
      apply nz i
      rw [sub_eq_zero.mp hzero]
      exact mem_ker.mp hb.1
    have lt := dot_self_pos_of_ne_zero ub
    have orth : dotProduct b (Pi.single i 1 - b) = 0 := by
      rw [dotProduct_sub, dotProduct_single_one, hb.2.2 b hb.1, sub_self]
    rw [sub_dotProduct, orth, sub_zero, single_dotProduct, one_mul, Pi.sub_apply,
      Pi.single_eq_same] at lt
    refine Exists.elim (exists_complement_row D hb.2.2) (fun w hw => ?_)
    have form : signedRow D w i (b i) = HSMul.hSMul (1 - b i) b := by
      funext j
      simp only [signedRow, hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases e : j = i
      case pos => rw [ite_eq_left e, e, Pi.single_eq_same, mul_comm]
      case neg =>
        rw [ite_eq_right e, Pi.single_eq_of_ne e, zero_sub, mul_neg, <- neg_mul, neg_sub]
    refine Exists.intro i (Exists.intro (b i) (Exists.intro w
      (And.intro pos (And.intro (sub_pos.mp lt) ?_))))
    rw [form, map_smul, mem_ker.mp hb.1, smul_zero, map_smul, smul_eq_mul]
    exact And.intro rfl (mul_ne_zero (ne_of_gt lt) hb.2.1)
  case mpr =>
    intro h
    refine Exists.elim h (fun i hi => ?_)
    refine Exists.elim hi (fun a ha => ?_)
    refine Exists.elim ha (fun w hw => ?_)
    exact Exists.intro (signedRow D w i a) (And.intro (mem_ker.mpr hw.2.2.1) hw.2.2.2)

omit [Fintype I] in
/-- Nonnegative weights cannot detect a relation by evaluation against one row. -/
theorem nonnegative_row_eq_zero [Finite I]
    (D : LinearMap (RingHom.id K) (I -> K) V) (w : Dual K V)
    (c x : I -> K) (pos : forall i, 0 <= c i)
    (row : forall i, x i = c i * w (D (Pi.single i 1))) (rel : D x = 0) :
    x = 0 := by
  let _ := Fintype.ofFinite I
  let u := fun i => w (D (Pi.single i 1))
  have sum : (Finset.univ.sum fun i => x i * u i) = 0 := by
    have h := congrArg (fun y => w (D y)) ((Pi.basisFun K I).sum_repr x)
    simpa only [map_sum, map_smul, Pi.basisFun_apply, Pi.basisFun_repr, smul_eq_mul,
      rel, map_zero] using h
  have nn (i : I) (_ : Membership.mem Finset.univ i) : 0 <= x i * u i := by
    rw [row i, mul_assoc]
    exact mul_nonneg (pos i) (mul_self_nonneg _)
  funext i
  have eq := (Finset.sum_eq_zero_iff_of_nonneg nn).mp sum i (Finset.mem_univ _)
  rcases mul_eq_zero.mp eq with hx | hu
  case inl => exact hx
  case inr =>
    change w (D (Pi.single i 1)) = 0 at hu
    rw [row i, hu, mul_zero]
    rfl

/-- Convert coordinate values of a functional to a weighted column. -/
def weightedColumn (c : I -> K) : LinearMap (RingHom.id K) (Dual K (I -> K)) (I -> K) where
  toFun f i := c i * f (Pi.single i 1)
  map_add' := by
    intro f g
    funext i
    exact mul_add _ _ _
  map_smul' := by
    intro a f
    funext i
    exact mul_left_comm (c i) a (f (Pi.single i 1))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The weighted column induces a symmetric pairing on the dual. -/
theorem apply_weightedColumn (c : I -> K) (p q : Dual K (I -> K)) :
    p (weightedColumn c q) =
      Finset.univ.sum fun i => c i * (p (Pi.single i 1) * q (Pi.single i 1)) := by
  have h := congrArg p ((Pi.basisFun K I).sum_repr (weightedColumn c q))
  simp only [map_sum, map_smul, Pi.basisFun_apply, Pi.basisFun_repr, smul_eq_mul] at h
  refine h.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  change c i * q (Pi.single i 1) * p (Pi.single i 1) = _
  rw [mul_assoc, mul_comm (q _)]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype I] in
/-- Exchanging the two arguments preserves the weighted pairing. -/
theorem weightedColumn_symm [Finite I] (c : I -> K) (p q : Dual K (I -> K)) :
    p (weightedColumn c q) = q (weightedColumn c p) := by
  let _ := Fintype.ofFinite I
  rw [apply_weightedColumn, apply_weightedColumn]
  exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm (p _)])

omit [Fintype I] in
/-- The pairing for positive weights is positive definite. -/
theorem weightedColumn_pos [Finite I] {c : I -> K} (pos : forall i, 0 < c i)
    {p : Dual K (I -> K)} (nz : Not (p = 0)) : 0 < p (weightedColumn c p) := by
  let _ := Fintype.ofFinite I
  have nn : 0 <= p (weightedColumn c p) := by
    rw [apply_weightedColumn]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (pos i).le (mul_self_nonneg _))
  refine lt_of_le_of_ne nn (fun eq => nz ?_)
  have col := nonnegative_row_eq_zero p LinearMap.id c (weightedColumn c p)
    (fun i => (pos i).le) (fun _ => rfl) eq.symm
  apply (Pi.basisFun K I).ext
  intro i
  have z : c i * p (Pi.single i 1) = 0 := congrFun col i
  rw [Pi.basisFun_apply, zero_apply]
  exact (mul_eq_zero.mp z).resolve_left (ne_of_gt (pos i))

omit [Fintype I] in
/-- Positive weights reproduce every column displacement even for dependent columns. -/
theorem exists_weighted_replacement [Finite I]
    (D : LinearMap (RingHom.id K) (I -> K) V) {c : I -> K} (pos : forall i, 0 < c i)
    (x : I -> K) :
    Exists fun w : Dual K V => D (weightedColumn c (w.comp D)) = D x := by
  let A := D.comp ((weightedColumn c).comp D.dualMap)
  suffices Membership.mem A.range (D x) from mem_range.mp this
  by_contra h
  refine Exists.elim (Submodule.exists_le_ker_of_notMem h) (fun w hw => ?_)
  have nz : Not (w.comp D = 0) := fun eq => hw.1 (LinearMap.congr_fun eq x)
  have gt := weightedColumn_pos pos nz
  have z : w (A w) = 0 := mem_ker.mp (hw.2 (mem_range_self A w))
  exact (ne_of_gt gt) z

omit [Fintype I] in
/-- The minimum weighted squared residual is attained, with a simultaneous
certificate in the kernel. The value is positive exactly for a detected
relation, and the last identity gives the gap to every competing row. -/
theorem exists_weighted_residual [Finite I]
    (D : LinearMap (RingHom.id K) (I -> K) V) (p : Dual K (I -> K))
    {c : I -> K} (pos : forall i, 0 < c i) :
    Exists fun w : Dual K V => Exists fun b : I -> K =>
      And (b = weightedColumn c (p - w.comp D)) (And (D b = 0)
        (And (0 < p b <-> Exists fun x => And (D x = 0) (Not (p x = 0)))
          (forall v : Dual K V, (p - v.comp D) (weightedColumn c (p - v.comp D)) =
            p b + ((w - v).comp D) (weightedColumn c ((w - v).comp D))))) := by
  let R := weightedColumn c
  refine Exists.elim (exists_weighted_replacement D pos (R p)) (fun w hw => ?_)
  let q := p - w.comp D
  let b := R q
  have db : D b = 0 := by
    change D (weightedColumn c (p - w.comp D)) = 0
    rw [map_sub, map_sub, hw, sub_self]
  have value : q (R q) = p b := by
    change (p - w.comp D) b = p b
    rw [sub_apply, comp_apply, db, map_zero, sub_zero]
  refine Exists.intro w (Exists.intro b (And.intro rfl (And.intro db (And.intro ?_ ?_))))
  case refine_1 =>
    constructor
    case mp => exact fun gt => Exists.intro b (And.intro db (ne_of_gt gt))
    case mpr =>
      intro h
      refine Exists.elim h (fun x hx => ?_)
      rw [<- value]
      refine weightedColumn_pos pos (fun eq => hx.2 ?_)
      have ev : (p - w.comp D) x = 0 := LinearMap.congr_fun eq x
      rwa [sub_apply, comp_apply, hx.1, map_zero, sub_zero] at ev
  case refine_2 =>
    intro v
    let e := (w - v).comp D
    have ortho : e (R q) = 0 := by
      change (w - v) (D b) = 0
      rw [db, map_zero]
    have split : p - v.comp D = q + e := by
      unfold q e
      rw [sub_comp, sub_add_sub_cancel]
    change (p - v.comp D) (R (p - v.comp D)) = p b + e (R e)
    rw [split, map_add, add_apply, map_add, map_add, value, ortho,
      show q (R e) = e (R q) from weightedColumn_symm c q e, ortho, add_zero, zero_add]

omit [Fintype I] in
/-- Every weighted relation gives a lower bound on every candidate's cost.
At the optimal row its own residual realizes equality. -/
theorem weighted_residual_lower [Finite I]
    (D : LinearMap (RingHom.id K) (I -> K) V) (p z : Dual K (I -> K))
    {c : I -> K} (pos : forall i, 0 < c i)
    (rel : D (weightedColumn c z) = 0) (v : Dual K V) :
    p (weightedColumn c z) + p (weightedColumn c z) <=
      (p - v.comp D) (weightedColumn c (p - v.comp D)) + z (weightedColumn c z) := by
  let q := p - v.comp D
  let R := weightedColumn c
  have nn : 0 <= (q - z) (R (q - z)) := by
    by_cases h : q - z = 0
    case pos => rw [h, zero_apply]
    case neg => exact (weightedColumn_pos pos h).le
  have val : q (R z) = p (R z) := by
    change (p - v.comp D) (weightedColumn c z) = _
    rw [sub_apply, comp_apply, rel, map_zero, sub_zero]
  rw [map_sub R q z, sub_apply, map_sub q (R q) (R z), map_sub z (R q) (R z),
    show z (R q) = q (R z) from weightedColumn_symm c z q, val] at nn
  change p (R z) + p (R z) <= q (R q) + z (R z)
  rw [sub_nonneg, le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add] at nn
  exact nn

end LinearMap

namespace LinearMap

variable {F E W J : Type*} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup W] [Module F W] [Fintype J]

/-- Add one vector from each of the indicated images. -/
def sumRanges (A : J -> LinearMap (RingHom.id F) E W) :
    LinearMap (RingHom.id F) ((i : J) -> (A i).range) W where
  toFun v := Finset.univ.sum fun i => (v i).val
  map_add' x y := by
    change (Finset.univ.sum fun i => (x i).val + (y i).val) = _
    exact Finset.sum_add_distrib
  map_smul' a x := by
    change (Finset.univ.sum fun i => HSMul.hSMul a (x i).val) =
      HSMul.hSMul a (Finset.univ.sum fun i => (x i).val)
    exact Finset.smul_sum.symm

/-- If a family of operators sums to zero, each common input gives a
relation between their images. All relations have this form exactly when
the image dimensions sum to the two ranks of the joint maps. -/
theorem common_lift_iff_rank [FiniteDimensional F E]
    (A : J -> LinearMap (RingHom.id F) E W)
    (cancel : forall x, (Finset.univ.sum fun i => A i x) = 0) :
    (forall v : (i : J) -> (A i).range,
      (Finset.univ.sum fun i => (v i).val) = 0 ->
      Exists fun x => forall i, A i x = (v i).val) <->
    (Finset.univ.sum fun i => finrank F (A i).range) =
      finrank F (sumRanges A).range +
        finrank F (LinearMap.pi fun i => (A i).rangeRestrict).range := by
  let T := LinearMap.pi fun i => (A i).rangeRestrict
  let S := sumRanges A
  have inc : T.range <= S.ker := by
    intro v hv
    have h := LinearMap.mem_range.mp hv
    cases h with
    | intro x hx =>
      subst v
      exact LinearMap.mem_ker.mpr (cancel x)
  have dim := S.finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype] at dim
  constructor
  case mp =>
    intro lift
    have eq : T.range = S.ker := by
      apply le_antisymm inc
      intro v hv
      exact (lift v (LinearMap.mem_ker.mp hv)).elim fun x hx =>
        LinearMap.mem_range.mpr (Exists.intro x (funext fun i => Subtype.ext (hx i)))
    rw [<- eq] at dim
    exact dim.symm
  case mpr =>
    intro size v hv
    have eq : T.range = S.ker := Submodule.eq_of_le_of_finrank_eq inc
      (Nat.add_left_cancel (size.symm.trans dim.symm))
    have mem : Membership.mem T.range v := by
      rw [eq]
      exact LinearMap.mem_ker.mpr hv
    exact (LinearMap.mem_range.mp mem).elim fun x hx =>
      Exists.intro x fun i => congrArg Subtype.val (congrFun hx i)

end LinearMap
