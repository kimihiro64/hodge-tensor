/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import MarkedCharge

/-!
# From one marked reading to exact recovery of every column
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


open scoped Classical

variable {r : Nat} (f : V -> Complex) (y : V) (t : Fin (r+1) -> V)

/-- Delete one redundant row. Even the copying matrix can be
chosen before the list of requested values. -/
theorem fold_level_rows (b : outsideImage X p A) (u : Fin (r+1) -> outsideImage X p A)
    (ok : oneMark X p V A f y t b u) :
    Exists fun C : Matrix (Fin (r+1)) (Fin r) Real =>
      forall c : Fin (r+1) -> Complex, Exists fun D : Matrix (Fin r) (Fin (r+1)) Real =>
        C * D = levelTests X V f y t c := by
  refine Exists.elim (repeated_mark X p V A f y t b u ok) fun j hj => ?_
  let D (c : Fin (r+1) -> Complex) : Matrix (Fin r) (Fin (r+1)) Real :=
    Matrix.of fun k l => levelTests X V f y t c (j.succAbove k) l
  have row (i : Fin (r+1)) : Exists fun d : Fin r -> Real =>
      forall (c : Fin (r+1) -> Complex) (l : Fin (r+1)),
        Finset.univ.sum (fun k => d k * D c k l) = levelTests X V f y t c i l := by
    by_cases e : f y = f (t i)
    next =>
      refine Exists.intro (fun _ => 0) ?_
      intro c l
      simp [levelTests, e]
    next =>
      have other : Exists fun h => Not (h = j) /\ f (t h) = f (t i) := by
        by_cases same : i = j
        next =>
          subst i
          exact hj.resolve_left e
        next => exact Exists.intro i (And.intro same rfl)
      refine Exists.elim other fun h hh =>
        Exists.elim (Fin.exists_succAbove_eq hh.1) fun k hk =>
        Exists.intro (fun m => if k = m then 1 else 0) ?_
      intro c l
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      next => simp [D, levelTests, hk, hh.2]
      next =>
        intro m _ hm
        simp [Ne.symm hm]
  refine Exists.intro (Matrix.of fun i => (row i).choose) ?_
  intro c
  refine Exists.intro (D c) ?_
  apply Matrix.ext
  intro i l
  rw [Matrix.mul_apply]
  exact (row i).choose_spec c l

set_option maxHeartbeats 1700000 in
/-- No divisibility correction is needed in the recovered table. -/
theorem folded_budget (s : Fin r -> lowSample X p V) (tables : readsTables X p V s)
    (b : outsideImage X p A) (u : Fin (r+1) -> outsideImage X p A)
    (ok : oneMark X p V A f y t b u) :
    Exists fun F : sampleReader X p V => Exists fun E : Fin (r+1) -> sampleReader X p V =>
      calibratedAt X p V y F /\ (forall i, calibratedAt X p V (t i) (E i)) /\
        forall c, linkBudget X p V s r (levelTests X V f y t c) F E := by
  refine Exists.elim (fold_level_rows X p V A f y t b u ok) fun C hc =>
    Exists.elim (tables (r+1) y t C) fun F hf => Exists.elim hf fun E he =>
    Exists.intro F (Exists.intro E (And.intro he.1 (And.intro he.2.1 ?_)))
  intro c
  refine Exists.elim (hc c) fun D hd =>
    Exists.intro D (Exists.intro 0 (Exists.intro 2 (Exists.intro 0
      (Exists.intro 1 (Exists.intro 0 ?_)))))
  dsimp only
  rw [he.2.2, hd]
  refine And.intro le_rfl (And.intro le_rfl (And.intro le_rfl (And.intro zero_lt_one
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
  next =>
    intro i j
    let z (x : V) : Int := if f x = c j then 1 else 0
    exact Exists.intro (z (t i) - z y) (by simp [levelTests, z])
  next =>
    intro i j
    exact Exists.intro 0 (by simp)
  next => simp [Matrix.frobeniusSq]
  next =>
    have smaller : (r : Real) < ((r+1 : Nat) : Real) := Nat.cast_lt.mpr (Nat.lt_succ_self r)
    have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simpa using mul_lt_mul_of_pos_right smaller pos

end
end LegendreTensor.Hodge
