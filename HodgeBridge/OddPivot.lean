/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LiftRelations

/-!
# An odd coefficient forced by the price of the identity
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

variable (A : Closeds X.left) (z : X.left) (a : linkClass X p (Min.min V U))


variable {n : Nat} (y : V) (t : Fin n -> V)
    (b : outsideImage X p A) (u : Fin n -> outsideImage X p A)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5000 in
/-- An all-even residual would realize the identity with one fewer
column. Transport the table to a single stalk before testing its price. -/
theorem residual_odd (read : readsTransition X p v hp U V a)
    (ref : fixedLift X p hp U V A a y b)
    (rows : forall i, fixedLift X p hp U V A a (t i) (u i))
    (width : Module.finrank Rat (liftKernel X p v A) < n)
    (R : Fin n -> Fin n -> Int) (data : liftResidual X p A b u R) :
    Exists fun k => Exists fun j => Odd (R k j) := by
  by_contra no
  have even (i j : Fin n) : Even (R i j) := by
    by_contra h
    exact no (Exists.intro i (Exists.intro j (Int.not_even_iff_odd.mp h)))
  let r := Module.finrank Rat (liftKernel X p v A)
  refine Exists.elim data.2 fun L hl =>
    Exists.elim (exact_test_capacity X p hp V r) fun s hs =>
    Exists.elim (centered_samples X p v hp U V A a read s hs.1 y t b u ref rows)
      fun F hf => Exists.elim hf fun E he =>
    Exists.elim (he.2.2 L) fun D hd => ?_
  let Z := liftTable X p A b u L
  let G : Matrix (Fin n) (Fin n) Real := Matrix.of fun i j => (R i j : Real)
  have eq : Z + G = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.one_apply]
    exact hl i j
  refine Exists.elim (hs.1 n y (fun _ => y) (sampleDifferences X p V s F E))
    fun F' hf' => Exists.elim hf' fun E' he' =>
    Exists.elim (germ_identity_price X p hp V s y (hs.2 y).1) fun W hw => ?_
  apply hw.2.2 n y (fun _ => y) hw.1 (fun _ => hw.1) F' E' he'.1 he'.2.1
  refine Exists.intro D (Exists.intro G (Exists.intro 2 (Exists.intro 0
    (Exists.intro 1 (Exists.intro 0 ?_)))))
  dsimp only
  rw [he'.2.2, hd]
  refine And.intro le_rfl (And.intro le_rfl (And.intro le_rfl (And.intro zero_lt_one
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
  next =>
    intro i j
    refine Exists.intro ((if i = j then 1 else 0) - R i j) ?_
    have h : Z = 1 - G := eq_sub_iff_add_eq.mpr eq
    change ((2 : Nat) : Real)^0 * Z i j = _
    rw [h]
    simp [G, Matrix.one_apply]
  next =>
    intro i j
    refine Exists.elim (even i j) fun k hk => Exists.intro k ?_
    simp [G, hk, two_mul]
  next =>
    change (1 - (Z + G)).frobeniusSq <= _
    rw [eq, sub_self]
    simp [Matrix.frobeniusSq]
  next =>
    have smaller : (r : Real) < n := Nat.cast_lt.mpr width
    have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simpa using mul_lt_mul_of_pos_right smaller pos

/-- The weights and marked index can be fixed before any coordinate
is chosen. The relation is on the actual centered ambient lifts. -/
theorem odd_lift_relation (read : readsTransition X p v hp U V a)
    (ref : fixedLift X p hp U V A a y b)
    (rows : forall i, fixedLift X p hp U V A a (t i) (u i))
    (width : Module.finrank Rat (liftKernel X p v A) < n) :
    Exists fun w : Fin n -> Int =>
      liftSum X p A b u w = 0 /\ Exists fun j => Odd (w j) := by
  refine Exists.elim (lift_residual_exists X p A b u) fun R hr =>
    Exists.elim (residual_odd X p v hp U V A a y t b u read ref rows width R hr)
      fun k hk => Exists.intro (R k) (And.intro (hr.1 k) hk)

end
end LegendreTensor.Hodge
