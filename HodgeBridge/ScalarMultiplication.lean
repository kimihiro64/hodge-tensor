/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import StableCharges

/-!
# Paired analytic readers with unrestricted shared ambient data
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (hp : 0 < p) (U V : PatchOpen X)
    (A : Closeds X.left) (z : X.left)
    {m r n : Nat} (s : Fin m -> lowSample X p V) (x : V)

/-- Both readers may vary by row, including the reader at the center. -/
def pairedRows (F E : Fin n -> sampleReader X p V) : Matrix (Fin n) (Fin m) Real :=
  Matrix.of fun i j => (E i - F i) (s j)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4800 in
include hp in
omit [IsProjective X.hom] in
/-- The same matrix of rational relations works for all pairs. -/
theorem paired_germ_rank (gen : germGenerators X p V x s r) :
    Exists fun W : PatchOpen X => Membership.mem W x.val /\ W <= V /\
      forall n : Nat, forall t : Fin n -> V, (forall i, Membership.mem W (t i).val) ->
      forall F E : Fin n -> sampleReader X p V,
        (forall i, calibratedAt X p V x (F i)) ->
        (forall i, calibratedAt X p V (t i) (E i)) ->
        forall D : Matrix (Fin m) (Fin n) Real, (pairedRows X p V s F E * D).rank <= r := by
  classical
  refine Exists.elim gen fun b hb => Exists.elim hb fun d hd => Exists.elim hd fun c hc => ?_
  let u (j : Fin m) := HSMul.hSMul (d j + 1) (s j) -
    Finset.univ.sum (fun k => HSMul.hSMul (c k j) (b k))
  have pick (j : Fin m) := locally_rational X p V hp (u j) x (hc j)
  let N (j : Fin m) := (pick j).choose_spec.choose
  have mem (J : Finset (Fin m)) : Membership.mem (J.inf N) x.val := by
    induction J using Finset.induction_on with
    | empty => rw [Finset.inf_empty]; exact trivial
    | @insert j J _ ih =>
      rw [Finset.inf_insert]
      exact And.intro (pick j).choose_spec.choose_spec.1 ih
  let W := Min.min V (Finset.univ.inf N)
  refine Exists.intro W (And.intro (And.intro x.property (mem _)) (And.intro inf_le_left ?_))
  intro n t ht F E hf he D
  let P := pairedRows X p V b F E
  let Q : Matrix (Fin r) (Fin m) Real :=
    Matrix.of fun k j => (c k j : Real) / ((d j + 1 : Nat) : Real)
  have split : pairedRows X p V s F E = P * Q := by
    apply Matrix.ext
    intro i j
    have le : W <= N j := inf_le_right.trans (Finset.inf_le (Finset.mem_univ j))
    have same := (pick j).choose_spec.choose_spec.2.2
    let g := E i - F i
    have kill : g (u j) = 0 := by
      unfold g
      rw [AddMonoidHom.sub_apply, he i _ _ (same (t i) (le (ht i))),
        hf i _ _ (same x (pick j).choose_spec.choose_spec.1), sub_self]
    change g (HSMul.hSMul (d j + 1) (s j) -
      Finset.univ.sum (fun k => HSMul.hSMul (c k j) (b k))) = 0 at kill
    rw [map_sub, map_nsmul, nsmul_eq_mul, map_sum, sub_eq_zero] at kill
    have pos : 0 < ((d j + 1 : Nat) : Real) := Nat.cast_pos.mpr (Nat.succ_pos _)
    change g (s j) = (P * Q) i j
    rw [Matrix.mul_apply]
    simp only [Q, Matrix.of_apply, <- mul_div_assoc, <- Finset.sum_div]
    rw [eq_div_iff (ne_of_gt pos), mul_comm, kill]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rfl
  rw [split]
  exact (Matrix.rank_mul_le_left _ D).trans ((Matrix.rank_mul_le_left P Q).trans
    (P.rank_le_card_width.trans (Fintype.card_fin r).le))

/-- Each entry may use a different function of the full ambient class.
It need not be linear, continuous, rational, or bounded. -/
def pairedTable (F E : Fin n -> sampleReader X p V)
    (D : Matrix (Fin m) (Fin n) Real) (b c : Fin n -> PeriodDomain X p)
    (H : Fin n -> Fin n -> PeriodDomain X p -> Real) :=
  pairedRows X p V s F E * D + Matrix.of (fun i j => H i j (c i) - H i j (b i))

omit [IsProjective X.hom] in
theorem paired_cancel (F E : Fin n -> sampleReader X p V)
    (D : Matrix (Fin m) (Fin n) Real) (b : Fin n -> PeriodDomain X p)
    (H : Fin n -> Fin n -> PeriodDomain X p -> Real) :
    pairedTable X p V s F E D b b H = pairedRows X p V s F E * D := by
  apply Matrix.ext
  intro i j
  simp only [pairedTable, Matrix.add_apply, Matrix.of_apply, sub_self, add_zero]

variable (P : chargeReturn X p U) [ContractibleSpace V]
    (a : linkClass X p (Min.min V U))

def representativeAt (y : V) (b : PeriodDomain X p) : Prop :=
  rationalPeriod X p v b = 1 /\ localizedAt X p hp U P V a y.val b

/-- The two-error price is assessed on the whole output. -/
def pairedBudget (r : Nat) (t : Fin n -> V) (b c : Fin n -> PeriodDomain X p)
    (T : Matrix (Fin n) (Fin n) Real) : Prop :=
  Exists fun F : Fin n -> sampleReader X p V =>
  Exists fun E : Fin n -> sampleReader X p V =>
    (forall i, calibratedAt X p V x (F i)) /\
    (forall i, calibratedAt X p V (t i) (E i)) /\
  Exists fun D : Matrix (Fin m) (Fin n) Real =>
  Exists fun H : Fin n -> Fin n -> PeriodDomain X p -> Real =>
  Exists fun G : Matrix (Fin n) (Fin n) Real =>
  Exists fun base : Nat => Exists fun h : Nat => Exists fun q : Nat => Exists fun e : Real =>
    let Z := pairedTable X p V s F E D b c H
    2 <= base /\ 1 <= q /\ 0 <= e /\ e < 1 /\
    (forall i j, Exists fun l : Int => (base : Real)^h * Z i j = l) /\
    (forall i j, Exists fun l : Int => G i j = (base : Real)^q * l) /\
    (T - (Z + G)).frobeniusSq <= e^2 * n /\
    ((h : Real) + q) * r * Real.log base <
      n * ((q * Real.log base - Real.log 2) * (1-e^2) + Real.log 2 - Real.log (1+e))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5600 in
/-- For each list of exceptional points the actual repeated lifts are
chosen before any readers or entrywise postprocessing. The same
neighborhood works for all list lengths and error parameters. -/
theorem paired_price (maximal : maximalQuiet X p v A z U) (ret : retractsCharges X p U P)
    (read : readsTransition X p v hp U V a) (gen : germGenerators X p V x s r) :
    Exists fun W : PatchOpen X => Membership.mem W x.val /\ W <= V /\
      forall n : Nat, forall t : Fin n -> V, (forall i, Membership.mem W (t i).val) ->
        (forall i, Membership.mem (exceptionSet X A U) (t i).val) ->
          Exists fun b : Fin n -> PeriodDomain X p =>
            (forall i, representativeAt X p v hp U V P a x (b i)) /\
            (forall i, representativeAt X p v hp U V P a (t i) (b i)) /\
            (forall F E : Fin n -> sampleReader X p V,
              (forall i, calibratedAt X p V x (F i)) ->
              (forall i, calibratedAt X p V (t i) (E i)) ->
              forall D H, (pairedTable X p V s F E D b b H).rank <= r) /\
            Not (pairedBudget X p V s x r t b b 1) := by
  refine Exists.elim (pair_near X p v hp U A z P V a maximal ret read x) fun N hN =>
    Exists.elim (paired_germ_rank X p hp V s x gen) fun O ho =>
    Exists.intro (Min.min N O) (And.intro (And.intro hN.1 ho.1)
      (And.intro (inf_le_left.trans hN.2.1) ?_))
  intro n t ht mem
  have pick (i : Fin n) := hN.2.2 (t i) (ht i).1 (mem i)
  let b (i : Fin n) := (pick i).choose
  have data (i : Fin n) := (pick i).choose_spec
  refine Exists.intro b (And.intro (fun i => And.intro (data i).1 (data i).2.1)
    (And.intro (fun i => And.intro (data i).1 (data i).2.2) (And.intro ?_ ?_)))
  next =>
    intro F E hf he D H
    rw [paired_cancel]
    exact ho.2.2 n t (fun i => (ht i).2) F E hf he D
  intro bad
  refine Exists.elim bad fun F hF => Exists.elim hF fun E hE =>
    Exists.elim hE.2.2 fun D hD => Exists.elim hD fun H hH =>
    Exists.elim hH fun G hG => Exists.elim hG fun base hb =>
    Exists.elim hb fun h hq => Exists.elim hq fun q he => Exists.elim he fun e test => ?_
  have width : (pairedTable X p V s F E D b b H).rank <= r := by
    rw [paired_cancel]
    exact ho.2.2 n t (fun i => (ht i).2) F E hE.1 hE.2.1 D
  have bound := Matrix.two_error_rank_log _ G test.1 test.2.1 test.2.2.2.2.1
    test.2.2.2.2.2.1 width test.2.2.1 (by rw [Fintype.card_fin]; exact test.2.2.2.2.2.2.1)
  rw [Fintype.card_fin] at bound
  exact (not_lt_of_ge bound) test.2.2.2.2.2.2.2

end
end LegendreTensor.Hodge
