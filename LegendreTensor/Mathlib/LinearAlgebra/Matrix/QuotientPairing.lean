/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.ThickReadings

/-!
# Pairing matrices on one family of quotients

If a list spans the kernel of the discarded coordinates, pairing
against that same list can lose at most twice the number of those
coordinates. A count by occupied slots absorbs this loss at the
three-quarter threshold.
-/

set_option autoImplicit false

noncomputable section
open Module

namespace Matrix

variable {K V W n : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] [Fintype n]

/-- A perfect pairing restricted on both sides to the same list.
The list can contain redundancies and the pairing need not be symmetric. -/
theorem pairing_rank_loss (pair : LinearMap (RingHom.id K) V (Module.Dual K V))
    (sep : Function.Injective pair) (v : n -> V)
    (drop : LinearMap (RingHom.id K) V W)
    (cover : drop.ker <= Submodule.span K (Set.range v)) :
    finrank K V <= (Matrix.of fun i j => pair (v j) (v i)).rank + 2 * finrank K W := by
  let A := drop.ker
  let read : LinearMap (RingHom.id K) V (n -> K) :=
    LinearMap.pi fun i => pair.flip (v i)
  let R := read.domRestrict A
  have row : Function.Exact A.subtype drop :=
    LinearMap.exact_iff.mpr (by rw [Submodule.range_subtype])
  have z (p : R.ker) (a : A) : pair p.val.val a = 0 := by
    have sub : Submodule.span K (Set.range v) <= (pair p.val.val).ker := by
      apply Submodule.span_le.mpr
      intro x hx
      refine hx.elim fun i hi => ?_
      rw [<- hi]
      exact congrFun (LinearMap.mem_ker.mp p.property) i
    exact sub (cover a.property)
  have dim := BaseLocusObstruction.principal_bound A.subtype drop row
    (LinearMap.id : Module.End K V) Function.surjective_id
    (pair.comp (A.subtype.comp R.ker.subtype))
    (sep.comp (A.subtype_injective.comp R.ker.subtype_injective)) z
  let M : Matrix n n K := Matrix.of fun i j => pair (v j) (v i)
  have bound : finrank K R.range <= M.rank := by
    rw [rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    rw [LinearMap.range_domRestrict]
    refine le_trans (Submodule.map_mono cover) ?_
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    intro y hy
    refine hy.elim fun x hx => ?_
    refine hx.1.elim fun j hj => ?_
    rw [<- hx.2, <- hj]
    exact Submodule.subset_span (Set.mem_range_self (f := M.col) j)
  have rk : finrank K drop.range + finrank K A = finrank K V :=
    drop.finrank_range_add_finrank_ker
  have tot := R.finrank_range_add_finrank_ker
  have le : finrank K drop.range <= finrank K W := drop.range.finrank_le
  change finrank K V <= M.rank + 2 * finrank K W
  omega

/-- The unit and top choices on all unoccupied slots already
give enough room. Each extra direction uses at most two slots. -/
theorem slot_reserve (s r : Nat) (many : 6 <= s) :
    8 * (1 + s + r) <= 2 ^ s + r * 2 ^ (s - 2) := by
  have base : 8 * (1 + s) <= 2 ^ s := by
    induction s, many using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      omega
  have two : 8 <= 2 ^ (s - 2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 <= s - 2 by omega)
  have count := Nat.mul_le_mul_left r two
  omega

/-- Retaining differences in a single family suffices. A common
change of coordinates such as twisting can be built into drop. -/
theorem three_quarters_pairing (pair : LinearMap (RingHom.id K) V (Module.Dual K V))
    (sep : Function.Injective pair) (v : n -> V)
    (drop : LinearMap (RingHom.id K) V W)
    (gen : Set V) (span : drop.ker <= Submodule.span K gen)
    (rep : forall x, Membership.mem gen x ->
      _root_.Exists fun i => _root_.Exists fun j => v i - v j = x)
    (s r : Nat) (many : 6 <= s) (low : finrank K W <= 1 + s + r)
    (high : 2 ^ s + r * 2 ^ (s - 2) <= finrank K V) :
    3 * finrank K V <= 4 * (Matrix.of fun i j => pair (v j) (v i)).rank := by
  have cover : drop.ker <= Submodule.span K (Set.range v) := by
    refine le_trans span (Submodule.span_le.mpr ?_)
    intro x hx
    refine (rep x hx).elim fun i hi => hi.elim fun j hj => ?_
    rw [<- hj]
    exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self i))
      (Submodule.subset_span (Set.mem_range_self j))
  have loss := pairing_rank_loss pair sep v drop cover
  have budget := slot_reserve s r many
  omega

end Matrix

namespace MvPolynomial

variable {R K X I : Type*} [CommRing R] [Field K] [Finite I]

/-- Use all coefficients of all the shifts. One set of rows
works for evaluations at every precision, even at different points. -/
theorem shift_evaluation_rows (P : I -> MvPolynomial X R)
    (s : I -> Finset (Finsupp X Nat)) :
    Exists fun k : Nat => Exists fun rows : Fin k -> Finsupp X Nat =>
    forall z : X -> R, Exists fun Y : Matrix (Fin 1) (Fin k) R =>
    let B := markedMatrix P s rows (fun _ : Fin 1 => 0)
    (forall a (j : Sigma fun i => s i),
      (Y * B) a (Sum.inl j) = eval z (monomial j.snd.val 1 * P j.fst)) /\
    (Y * B) 0 (Sum.inr 0) = 1 := by
  classical
  let _ := Fintype.ofFinite I
  let T := Sum (Sigma fun i => s i) (Fin 1)
  let F : T -> MvPolynomial X R :=
    Sum.elim (fun j => monomial j.snd.val 1 * P j.fst) (fun _ => monomial 0 1)
  let S := Finset.univ.biUnion fun j => (F j).support
  let k := Fintype.card S
  let e := (Fintype.equivFin S).symm
  let rows : Fin k -> Finsupp X Nat := fun j => (e j).val
  refine Exists.intro k (Exists.intro rows (fun z => ?_))
  let m : Finsupp X Nat -> R := fun d => d.support.prod fun i => z i ^ d i
  let Y : Matrix (Fin 1) (Fin k) R := Matrix.of fun _ j => m (rows j)
  let B := markedMatrix P s rows (fun _ : Fin 1 => 0)
  have eq (a : Fin 1) (j : T) : (Y * B) a j = eval z (F j) := by
    have sub : (F j).support <= S := fun _ hx =>
      Finset.mem_biUnion.mpr (Exists.intro j (And.intro (Finset.mem_univ _) hx))
    have coeff (l : Fin k) : B l j = (F j).coeff (rows l) := by
      cases j <;> rfl
    let b : Finsupp X Nat -> R := fun u => (F j).coeff u * m u
    rw [Matrix.mul_apply, eval_eq]
    change _ = (F j).support.sum b
    have pad : (F j).support.sum b = S.sum b := by
      apply Finset.sum_subset sub
      intro u _ hu
      have zero := not_not.mp (mt mem_support_iff.mpr hu)
      exact mul_eq_zero_of_left zero _
    rw [pad, <- Finset.sum_attach S b]
    refine Fintype.sum_equiv e _ (fun l => b l.val) ?_
    intro l
    rw [coeff, mul_comm]
    rfl
  refine Exists.intro Y (And.intro (fun a j => eq a (Sum.inl j)) ?_)
  change (Y * B) 0 (Sum.inr 0) = 1
  rw [eq]
  change eval z (monomial 0 1) = 1
  rw [monomial_zero', map_one, map_one]

/-- No compatibility of approximate points between levels is needed.
Separatedness is used on one nonzero minor of the shifts. -/
theorem exists_zero_of_precision [Finite X]
    {E : Type*} [Field E] [Algebra K E] [IsAlgClosed E]
    (P : I -> MvPolynomial X R) (f : RingHom R K) (hf : Function.Injective f)
    (J : Ideal R) (sep : forall x, (forall e : Nat, Membership.mem (J ^ e) x) -> x = 0)
    (lift : forall e : Nat, Exists fun z : X -> R =>
      forall i, Membership.mem (J ^ e) (eval z (P i))) :
    Exists fun x : X -> E => forall i, aeval x (map f (P i)) = 0 := by
  classical
  let _ := Fintype.ofFinite I
  let L := Ideal.span (Set.range fun i => map f (P i))
  have proper : Not (L = Top.top) := by
    intro top
    have mem : Membership.mem L 1 := (Ideal.eq_top_iff_one L).mp top
    refine (Ideal.mem_span_range_iff_exists_fun.mp mem).elim fun g hg => ?_
    let s := fun i => (g i).support
    refine (shift_evaluation_rows P s).elim fun k hk => hk.elim fun rows hr => ?_
    let A := shiftMatrix P s rows
    let marks := fun _ : Fin 1 => (0 : Finsupp X Nat)
    let B := markedMatrix P s rows marks
    have small : (B.map f).rank <= (A.map f).rank :=
      marked_rank_of_certificate P f g hg s rows marks (by
        intro a i x hx
        rw [show marks a = 0 from rfl, zero_add]
        exact hx)
    refine (Matrix.exists_rank_minor (A.map f)).elim fun u hu => hu.elim fun v hv => ?_
    let M := A.submatrix u v
    have zero : M.det = 0 := by
      apply sep
      intro e
      refine (lift e).elim fun z hz => (hr z).elim fun Y hY => ?_
      have kill (a : Fin 1) (b : Fin (A.map f).rank) :
          Membership.mem (J ^ e) ((Y * B) a (Sum.inl (v b))) := by
        rw [hY.1, map_mul]
        exact Ideal.mul_mem_left _ _ (hz _)
      have unit : Membership.mem (J ^ e)
          (1 - ((Y * B).submatrix id Sum.inr).det * 1) := by
        rw [Matrix.det_fin_one, Matrix.submatrix_apply, id_eq, hY.2, mul_one, sub_self]
        exact Ideal.zero_mem _
      have div := Matrix.reading_minor_mem f hf B small u (fun b => Sum.inl (v b))
        Y Sum.inr (J ^ e) kill 1 unit
      rw [pow_one] at div
      exact div
    have eq : f M.det = ((A.map f).submatrix u v).det := f.map_det M
    exact hv.2.2 (eq.symm.trans ((congrArg f zero).trans (map_zero f)))
  refine (Ideal.exists_le_maximal L proper).elim fun M hm => ?_
  refine (eq_vanishingIdeal_singleton_of_isMaximal E hm.1).elim fun x hx => ?_
  refine Exists.intro x fun i => ?_
  apply (mem_vanishingIdeal_singleton_iff x _).mp
  rw [<- hx]
  exact hm.2 (Ideal.subset_span (Set.mem_range_self i))

/-- A finite list may use different charts at different levels.
A uniformly bounded format is the essential finiteness input. -/
theorem exists_chart_of_precision {T : Type*} [Finite T] [Finite X]
    {E : Type*} [Field E] [Algebra K E] [IsAlgClosed E]
    (P : T -> I -> MvPolynomial X R) (f : RingHom R K) (hf : Function.Injective f)
    (J : Ideal R) (sep : forall x, (forall e : Nat, Membership.mem (J ^ e) x) -> x = 0)
    (lift : forall e : Nat, Exists fun t => Exists fun z : X -> R =>
      forall i, Membership.mem (J ^ e) (eval z (P t i))) :
    Exists fun t => Exists fun x : X -> E => forall i, aeval x (map f (P t i)) = 0 := by
  classical
  by_contra h
  have fail (t : T) : Exists fun e : Nat => Not (Exists fun z : X -> R =>
      forall i, Membership.mem (J ^ e) (eval z (P t i))) := by
    by_contra miss
    apply h
    refine Exists.intro t (exists_zero_of_precision (P t) f hf J sep ?_)
    intro e
    exact not_not.mp (fun bad => miss (Exists.intro e bad))
  choose bound bad using fail
  refine (Set.finite_range bound).bddAbove.elim fun e he => ?_
  refine (lift e).elim fun t ht => ht.elim fun z hz => ?_
  apply bad t
  exact Exists.intro z (fun i => Ideal.pow_le_pow_right
    (he (Set.mem_range_self t) : bound t <= e) (hz i))

end MvPolynomial

end
