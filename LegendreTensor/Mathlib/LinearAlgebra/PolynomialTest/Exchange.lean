/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A dimension bound for comparing labels

An ordered family of encodings uses a single space. After applying the
decoder for each label, quotient out a subspace containing all outputs
from later labels. The surviving diagonal ranks sum to at most the
dimension of the shared space. Earlier outputs may be arbitrary.
-/

set_option autoImplicit false

open Module

namespace LinearMap

variable {K V M I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup M] [Module K M] [Module.Finite K M] [Fintype I] [LinearOrder I]

/-- A triangular family carries the direct sum of the diagonal images. -/
theorem sum_finrank_range_comp_le_of_triangular {W : I -> Type*}
    [forall i, AddCommGroup (W i)] [forall i, Module K (W i)]
    [forall i, Module.Finite K (W i)]
    (E : I -> LinearMap (RingHom.id K) V M)
    (D : forall i, LinearMap (RingHom.id K) M (W i))
    (tri : forall i j, i < j -> (D i).comp (E j) = 0) :
    (Finset.univ.sum fun i => finrank K ((D i).comp (E i)).range) <= finrank K M := by
  classical
  let T := fun i => (D i).comp (E i)
  let X := fun i => (T i).range
  have sect (i : I) := (T i).rangeRestrict.exists_rightInverse_of_surjective
    (T i).range_rangeRestrict
  choose s hs using sect
  let G : LinearMap (RingHom.id K) (forall i, X i) M :=
    Finset.univ.sum fun i => (E i).comp ((s i).comp (LinearMap.proj i))
  have inj : Function.Injective G := by
    intro x y eq
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have h := congrArg (D i) eq
      simp only [G, LinearMap.sum_apply, comp_apply, proj_apply, map_sum] at h
      have hz : (Finset.univ.sum fun j => D i (E j (s j (x j))) -
          D i (E j (s j (y j)))) = 0 := by
        rw [Finset.sum_sub_distrib, h, sub_self]
      have off (j : I) (_ : Membership.mem Finset.univ j) (ne : Not (j = i)) :
          D i (E j (s j (x j))) - D i (E j (s j (y j))) = 0 := by
        rcases lt_or_gt_of_ne ne with lt | gt
        case inl => rw [ih j lt, sub_self]
        case inr =>
          have kill (v : V) : D i (E j v) = 0 := LinearMap.congr_fun (tri i j gt) v
          rw [kill, kill, sub_self]
      rw [Finset.sum_eq_single i off (by simp)] at hz
      have z := sub_eq_zero.mp hz
      have l : (T i).rangeRestrict (s i (x i)) = x i := LinearMap.congr_fun (hs i) (x i)
      have r : (T i).rangeRestrict (s i (y i)) = y i := LinearMap.congr_fun (hs i) (y i)
      exact l.symm.trans ((Subtype.ext z).trans r)
  have bound := finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at bound
  exact bound

/-- Each decoder may discard a different space of wrong outputs.
Only its dimension enters the bound, independent of overlap multiplicities. -/
theorem sum_finrank_range_comp_le_of_errors [Module.Finite K V]
    (E : I -> LinearMap (RingHom.id K) V M)
    (D : I -> LinearMap (RingHom.id K) M V)
    (U : I -> Submodule K V)
    (err : forall i j, i < j -> ((D i).comp (E j)).range <= U i) :
    (Finset.univ.sum fun i => finrank K ((D i).comp (E i)).range) <=
      finrank K M + Finset.univ.sum fun i => finrank K (U i) := by
  let F := fun i => (U i).mkQ.comp (D i)
  have tri (i j : I) (lt : i < j) : (F i).comp (E j) = 0 := by
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero (U i)).mpr
      (err i j lt (LinearMap.mem_range_self _ x))
  have bound := sum_finrank_range_comp_le_of_triangular E F tri
  refine le_trans ?_ (Nat.add_le_add_right bound _)
  rw [<- Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  let A := (D i).comp (E i)
  let R := (U i).mkQ.comp A.range.subtype
  have r : R.range = ((F i).comp (E i)).range := by
    simp only [R, LinearMap.range_comp, Submodule.range_subtype, F, A, Submodule.map_comp]
  have ker : finrank K R.ker <= finrank K (U i) := by
    let f : LinearMap (RingHom.id K) R.ker (U i) :=
      LinearMap.codRestrict (U i) (A.range.subtype.comp R.ker.subtype) fun x =>
        (Submodule.Quotient.mk_eq_zero (U i)).mp (LinearMap.mem_ker.mp x.property)
    apply LinearMap.finrank_le_finrank_of_injective (f := f)
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun u : U i => u.val) h))
  have dim := R.finrank_range_add_finrank_ker
  rw [r] at dim
  exact le_trans dim.symm.le (Nat.add_le_add_left ker _)

/-- If each test factors through the same list of letters and its
diagonal beats the joint wrong-output dimension by at least `gain`,
the number of labels times this gain is bounded by the list cost. -/
theorem card_mul_le_of_rank_gap [Module.Finite K V] {L : Type*} [Fintype L]
    (P Q : L -> I -> End K V) (T : I -> I -> End K V)
    (factor : forall i j, T i j = Finset.univ.sum fun l => (P l i).comp (Q l j))
    (U : I -> Submodule K V)
    (err : forall i j, i < j -> (T i j).range <= U i)
    (gain : Nat)
    (gap : forall i, gain + finrank K (U i) <= finrank K (T i i).range) :
    Fintype.card I * gain <= Fintype.card L * finrank K V := by
  let E : I -> LinearMap (RingHom.id K) V (L -> V) :=
    fun j => LinearMap.pi fun l => Q l j
  let D : I -> LinearMap (RingHom.id K) (L -> V) V :=
    fun i => Finset.univ.sum fun l => (P l i).comp (LinearMap.proj l)
  have eq (i j : I) : (D i).comp (E j) = T i j := by
    rw [factor]
    apply LinearMap.ext
    intro x
    simp only [D, E, comp_apply, sum_apply, proj_apply, pi_apply]
  have h := sum_finrank_range_comp_le_of_errors E D U (by
    intro i j lt
    rw [eq]
    exact err i j lt)
  have size : finrank K (L -> V) = Fintype.card L * finrank K V := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [size] at h
  refine Nat.le_of_add_le_add_right (le_trans ?_ h)
  have c : Fintype.card I * gain = Finset.univ.sum (fun _ : I => gain) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [c, <- Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [eq]
  exact gap i


omit [LinearOrder I] in
/-- If values on all labels can be prescribed simultaneously, restricting
the input to a subspace loses at most its codimension in total across
the individual outputs. The output spaces need not be the same. -/
theorem sum_rank_defect_le_of_surjective_pi [Module.Finite K V] {W : I -> Type*}
    [forall i, AddCommGroup (W i)] [forall i, Module K (W i)]
    [forall i, Module.Finite K (W i)]
    (T : forall i, LinearMap (RingHom.id K) V (W i))
    (h : Function.Surjective (LinearMap.pi T)) (U : Submodule K V) :
    (Finset.univ.sum fun i => finrank K (W i) -
      finrank K ((T i).comp U.subtype).range) <= finrank K V - finrank K U := by
  let B := fun i => ((T i).comp U.subtype).range
  let F := LinearMap.pi T
  let G : LinearMap (RingHom.id K) U (forall i, B i) :=
    LinearMap.pi fun i => ((T i).comp U.subtype).rangeRestrict
  have small : finrank K G.ker <= finrank K F.ker := by
    let J : LinearMap (RingHom.id K) G.ker F.ker :=
      LinearMap.codRestrict F.ker (U.subtype.comp G.ker.subtype) fun x => by
        apply LinearMap.mem_ker.mpr
        funext i
        exact congrArg (fun y : (forall j, B j) => (y i).val)
          (LinearMap.mem_ker.mp x.property)
    apply LinearMap.finrank_le_finrank_of_injective (f := J)
    intro x y eq
    exact Subtype.ext (Subtype.ext (congrArg (fun a : F.ker => a.val) eq))
  have full := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h, finrank_top, Module.finrank_pi_fintype] at full
  have part := G.finrank_range_add_finrank_ker
  have upper := G.range.finrank_le
  rw [Module.finrank_pi_fintype] at upper
  change (Finset.univ.sum fun i => finrank K (W i) - finrank K (B i)) <= _
  have he : (Finset.univ.sum fun i => finrank K (W i) - finrank K (B i)) +
      (Finset.univ.sum fun i => finrank K (B i)) =
      Finset.univ.sum fun i => finrank K (W i) := by
    rw [<- Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (B i).finrank_le
  omega

omit [LinearOrder I] in
/-- Among more independently prescribable labels than the codimension
of the restriction, at least one still has every possible value. -/
theorem exists_surjective_comp_subtype_of_lt_card [Module.Finite K V] {W : I -> Type*}
    [forall i, AddCommGroup (W i)] [forall i, Module K (W i)]
    [forall i, Module.Finite K (W i)]
    (T : forall i, LinearMap (RingHom.id K) V (W i))
    (h : Function.Surjective (LinearMap.pi T)) (U : Submodule K V)
    (hlt : finrank K V - finrank K U < Fintype.card I) :
    Exists fun i => Function.Surjective ((T i).comp U.subtype) := by
  by_contra hn
  apply (Nat.not_le_of_lt hlt)
  refine le_trans ?_ (sum_rank_defect_le_of_surjective_pi T h U)
  have hc : Fintype.card I = Finset.univ.sum (fun _ : I => 1) := by simp
  rw [hc]
  apply Finset.sum_le_sum
  intro i _
  have hlt' := Submodule.finrank_lt (K := K)
    (s := ((T i).comp U.subtype).range)
    (fun eq => hn (Exists.intro i (LinearMap.range_eq_top.mp eq)))
  exact Nat.sub_pos_of_lt hlt'

end LinearMap
