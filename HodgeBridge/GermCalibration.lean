/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FreeReaders
import GermSupport

/-!
# Exact capacity of the calibrated additive measurements
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] (p : Nat)
    (hp : 0 < p) (V : Opens (TopCat.of (ComplexPoint X)))

/-- The sections are fixed before the reference, sample points, or
matrix are chosen. The same sections work at coincident points. -/
def readsTables {m : Nat} (s : Fin m -> lowSample X p V) : Prop :=
  forall n : Nat, forall y : V, forall t : Fin n -> V,
    forall C : Matrix (Fin n) (Fin m) Real,
    Exists fun F : sampleReader X p V => Exists fun E : Fin n -> sampleReader X p V =>
      calibratedAt X p V y F /\ (forall i, calibratedAt X p V (t i) (E i)) /\
        sampleDifferences X p V s F E = C

include hp in
theorem tables_width (m : Nat) :
    Exists fun s : Fin m -> lowSample X p V =>
      readsTables X p V s /\
        forall x : V, forall r : Nat, germGenerators X p V x s r -> m <= r := by
  refine Exists.elim (free_samples X p V hp m) fun s hs => Exists.intro s ?_
  have tables : readsTables X p V s := by
    intro n y t C
    refine Exists.elim (hs y (fun _ => 0)) fun F hf => ?_
    have rows (i : Fin n) := hs (t i) (fun j => C i j)
    let E := fun i => (rows i).choose
    refine Exists.intro F (Exists.intro E (And.intro hf.1
      (And.intro (fun i => (rows i).choose_spec.1) ?_)))
    apply Matrix.ext
    intro i j
    change E i (s j) - F (s j) = C i j
    rw [hf.2, sub_zero]
    exact (rows i).choose_spec.2 j
  refine And.intro tables ?_
  intro x r gen
  refine Exists.elim (local_germ_rank X p V hp x s gen) fun W hw =>
    Exists.elim (tables m x (fun _ => x) 1) fun F hf => Exists.elim hf fun E he => ?_
  have rank := hw.2.2 m x (fun _ => x) hw.1 (fun _ => hw.1) F E he.1 he.2.1 1
  rw [he.2.2, Matrix.mul_one, Matrix.rank_one, Fintype.card_fin] at rank
  exact rank

include hp in
/-- The lower price for identity data is attained, including by
a calibration chosen on a single prescribed analytic point. -/
theorem exact_test_capacity (m : Nat) :
    Exists fun s : Fin m -> lowSample X p V =>
      readsTables X p V s /\
      forall x : V, germGenerators X p V x s m /\
        (forall r, germGenerators X p V x s r -> m <= r) /\
        forall F E, calibratedAt X p V x F ->
          (forall i : Fin m, calibratedAt X p V x (E i)) ->
            Not (linkBudget X p V s m (n := m) 1 F E) := by
  refine Exists.elim (tables_width X p hp V m) fun s hs =>
    Exists.intro s (And.intro hs.1 ?_)
  intro x
  have gen := own_generators X p V x s
  refine And.intro gen (And.intro (hs.2 x) ?_)
  intro F E hf he
  exact Exists.elim (germ_identity_price X p hp V s x gen) fun W hw =>
    hw.2.2 m x (fun _ => x) hw.1 (fun _ => hw.1) F E hf he

end
end LegendreTensor.Hodge
