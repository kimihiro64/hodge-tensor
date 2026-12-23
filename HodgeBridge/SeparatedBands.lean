/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import AnnularLift

/-!
# One unit on an infinite family of separated annuli
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (U : Opens (TopCat.of (ComplexPoint X))) (A : Closeds X.left)
    (z : X.left) (x : ComplexPoint X) (b : PeriodDomain X p)

variable (O : X.left.Opens) (f : LocalSection X O)

variable (N : Opens (TopCat.of (ComplexPoint X))) (E : Closeds X.left)

/-- One ambient observer works on every band. Both the neighborhood
and the algebraic deletion are fixed before the bands are chosen. -/
def bandFamily (R : Real) (P : Nat -> Opens (TopCat.of (ComplexPoint X))) : Prop :=
  (forall i, P i <= Min.min N (outside X (Max.max A E))) /\
  (forall i, carriesUnit X p U b (P i)) /\
  Exists fun r : Nat -> Real => r 0 = R /\ (forall i, 0 < r i) /\
    (forall i, 2 * r (i+1) < r i) /\
    forall i y, Membership.mem (P i) y ->
      2 * r (i+1) < sectionRadius X x O f y /\ sectionRadius X x O f y < r i

variable {P : Nat -> Opens (TopCat.of (ComplexPoint X))} {R : Real}

theorem bandFamily.separation (bands : bandFamily X p U A x b O f N E R P)
    {i j : Nat} (before : i < j) (y w : ComplexPoint X)
    (hy : Membership.mem (P i) y) (hw : Membership.mem (P j) w) :
    2 * sectionRadius X x O f w < sectionRadius X x O f y := by
  refine Exists.elim bands.2.2 fun r h => ?_
  have dec : Antitone r := antitone_nat_of_succ_le fun k =>
    (le_of_lt (lt_of_le_of_lt (by
      rw [two_mul]
      exact le_add_of_nonneg_right (h.2.1 (k+1)).le) (h.2.2.1 k)))
  exact lt_trans (mul_lt_mul_of_pos_left
    (lt_of_lt_of_le (h.2.2.2 j w hw).2 (dec before)) (zero_lt_two : (0:Real) < 2))
    (h.2.2.2 i y hy).1

theorem bandFamily.disjoint (bands : bandFamily X p U A x b O f N E R P)
    (i j : Nat) (ne : Not (j = i)) (y : ComplexPoint X)
    (hi : Membership.mem (P i) y) (hj : Membership.mem (P j) y) : False := by
  have h : 2 * sectionRadius X x O f y < sectionRadius X x O f y :=
    Or.elim (lt_or_gt_of_ne ne)
      (fun lt => bandFamily.separation X p U A x b O f N E bands lt y y hj hi)
      (fun gt => bandFamily.separation X p U A x b O f N E bands gt y y hi hj)
  rw [two_mul] at h
  exact not_lt_of_ge (le_add_of_nonneg_right dist_nonneg) h

set_option maxHeartbeats 1600000 in
/-- Iterate finite support extraction. There is no countable
additivity hypothesis on a cochain or bound on a singular chain. -/
theorem jointLift.bands (lift : jointLift X p A z U x b)
    (reg : punctureAt X z x O f) (hn : Membership.mem N x)
    (miss : Not (Membership.mem (E : Set X.left) z)) (hr : 0 < R) :
    Exists fun P => bandFamily X p U A x b O f N E R P := by
  let I := Subtype (fun a : Real => 0 < a)
  have step (r : I) :
      Exists fun t : I => 2 * t.val < r.val /\
        Exists fun J : Opens (TopCat.of (ComplexPoint X)) =>
          J <= Min.min N (outside X (Max.max A E)) /\
          carriesUnit X p U b J /\
          forall y, Membership.mem J y ->
            2 * t.val < sectionRadius X x O f y /\ sectionRadius X x O f y < r.val := by
    refine Exists.elim (jointLift.annulus X p U A z x b O f N E lift reg hn miss r.val r.property)
      fun a ha => Exists.elim ha.2 fun J hj => ?_
    let c := Min.min a r.val
    have pos : 0 < c := lt_min ha.1 r.property
    have two : 2 * (c / 2 / 2) = c / 2 := by rw [two_mul, add_halves]
    have less := half_lt_self pos
    refine Exists.intro (Subtype.mk (c/2/2) (half_pos (half_pos pos)))
      (And.intro (two.trans_lt (lt_of_lt_of_le less (min_le_right _ _)))
        (Exists.intro J (And.intro hj.1 (And.intro hj.2.2 ?_))))
    intro y hy
    exact And.intro (two.trans_lt (lt_trans (lt_of_lt_of_le less
      (min_le_left _ _)) (hj.2.1 y hy).1)) (hj.2.1 y hy).2
  let r : Nat -> I := Nat.rec (motive := fun _ => I) (Subtype.mk R hr)
    (fun _ u => (step u).choose)
  have row (i : Nat) := (step (r i)).choose_spec
  let J := fun i => (row i).2.choose
  have proof (i : Nat) := (row i).2.choose_spec
  exact Exists.intro J (And.intro (fun i => (proof i).1)
    (And.intro (fun i => (proof i).2.1) (Exists.intro (fun i => (r i).val)
      (And.intro rfl (And.intro (fun i => (r i).property)
        (And.intro (fun i => (row i).1) (fun i => (proof i).2.2)))))))

end
end LegendreTensor.Hodge
