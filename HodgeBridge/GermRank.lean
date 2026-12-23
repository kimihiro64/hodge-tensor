/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ConstantDescent

/-!
# The joint measurement cost after removing rational constants
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HomologicalComplex TopologicalSpace TopCat.Presheaf

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : Over (Spec (CommRingCat.of Complex)))
    [IsIntegral X.left] [Smooth X.hom] (p : Nat)
    (V : Opens (TopCat.of (ComplexPoint X)))

variable (hp : 0 < p) (x : V) {m r n : Nat} (s : Fin m -> lowSample X p V)

/-- Rational relations among the reduced germs at one center.
The integers clear a separate positive denominator in each column. -/
def germGenerators (r : Nat) : Prop :=
  Exists fun b : Fin r -> lowSample X p V =>
  Exists fun d : Fin m -> Nat => Exists fun c : Fin r -> Fin m -> Int =>
    forall j, reduceGerm X p x.val (sampleGerm X p V
      (HSMul.hSMul (d j + 1) (s j) -
        Finset.univ.sum (fun k => HSMul.hSMul (c k j) (b k))) x) = 0

abbrev sampleReader := AddMonoidHom (lowSample X p V) Real

/-- A unit measurement has the value q on every section with
rational germ q at its own observation point. -/
def calibratedAt (y : V) (E : sampleReader X p V) : Prop :=
  forall u : lowSample X p V, forall q : Rat,
    sampleGerm X p V u y = rationalGerm X p y.val q -> E u = q

/-- Subtraction occurs before applying any matrix to the readings. -/
def sampleDifferences (F : sampleReader X p V) (E : Fin n -> sampleReader X p V) :
    Matrix (Fin n) (Fin m) Real :=
  Matrix.of fun i j => (E i - F) (s j)

set_option maxHeartbeats 1400000 in
include hp in
private theorem common_rationals (u : Fin m -> lowSample X p V)
    (h : forall j, reduceGerm X p x.val (sampleGerm X p V (u j) x) = 0) :
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem W x.val /\ W <= V /\
        forall y z : V, Membership.mem W y.val -> Membership.mem W z.val ->
          forall F E, calibratedAt X p V y F -> calibratedAt X p V z E ->
            forall j, (E - F) (u j) = 0 := by
  classical
  have pick (j : Fin m) := locally_rational X p V hp (u j) x (h j)
  let N (j : Fin m) := (pick j).choose_spec.choose
  have mem (J : Finset (Fin m)) : Membership.mem (J.inf N) x.val := by
    induction J using Finset.induction_on with
    | empty => rw [Finset.inf_empty]; exact trivial
    | @insert j J _ ih =>
      rw [Finset.inf_insert]
      exact And.intro (pick j).choose_spec.choose_spec.1 ih
  let W := Min.min V (Finset.univ.inf N)
  refine Exists.intro W (And.intro (And.intro x.property (mem _)) (And.intro inf_le_left ?_))
  intro y z hy hz F E hf he j
  have le : W <= N j := inf_le_right.trans (Finset.inf_le (Finset.mem_univ j))
  have same := (pick j).choose_spec.choose_spec.2.2
  rw [AddMonoidHom.sub_apply, he _ _ (same z (le hz)), hf _ _ (same y (le hy)), sub_self]

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4500 in
include hp in
/-- One neighborhood works before the readers, sample size and
postprocessing matrix are selected. The charge is r, even for m
larger than r. The center need not itself be sampled. -/
theorem local_germ_rank (gen : germGenerators X p V x s r) :
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem W x.val /\ W <= V /\
      forall n : Nat, forall y : V, forall z : Fin n -> V,
        Membership.mem W y.val -> (forall i, Membership.mem W (z i).val) ->
        forall (F : sampleReader X p V) (E : Fin n -> sampleReader X p V),
          calibratedAt X p V y F -> (forall i, calibratedAt X p V (z i) (E i)) ->
          forall D : Matrix (Fin m) (Fin n) Real,
            (sampleDifferences X p V s F E * D).rank <= r := by
  refine Exists.elim gen fun b hb => Exists.elim hb fun d hd =>
    Exists.elim hd fun c hc => ?_
  let u (j : Fin m) := HSMul.hSMul (d j + 1) (s j) -
    Finset.univ.sum (fun k => HSMul.hSMul (c k j) (b k))
  refine Exists.elim (common_rationals X p V hp x u hc) fun W hw =>
    Exists.intro W (And.intro hw.1 (And.intro hw.2.1 ?_))
  intro n y z hy hz F E hf he D
  let P := sampleDifferences X p V b F E
  let Q : Matrix (Fin r) (Fin m) Real :=
    Matrix.of fun k j => (c k j : Real) / ((d j + 1 : Nat) : Real)
  have split : sampleDifferences X p V s F E = P * Q := by
    apply Matrix.ext
    intro i j
    have kill := hw.2.2 y (z i) hy (hz i) F (E i) hf (he i) j
    let g := E i - F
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

end
end LegendreTensor.Hodge
