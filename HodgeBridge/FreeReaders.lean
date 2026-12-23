/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Analysis.Complex.Cardinality
import RationalProbes

/-!
# Simultaneous interpolation by calibrated analytic readers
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

set_option maxHeartbeats 1300000 in
/-- A fixed family of sections works for every point and every row,
including the zero row. The maps are only additive. -/
theorem free_samples (hp : 0 < p) (n : Nat) :
    Exists fun s : Fin n -> lowSample X p V =>
      forall y : V, forall t : Fin n -> Real, Exists fun E : sampleReader X p V =>
        calibratedAt X p V y E /\ forall i, E (s i) = t i := by
  classical
  let I := Module.Free.ChooseBasisIndex Rat Complex
  let B := Module.Free.chooseBasis Rat Complex
  have inf : (Set.univ : Set I).Infinite := by
    intro h
    have fi : Finite I := Set.finite_univ_iff.mp h
    let := Fintype.ofFinite I
    have inj : Function.Injective (fun z : Complex => fun i : I => B.repr z i) :=
      fun _ _ eq => B.repr.injective (Finsupp.ext (congrFun eq))
    have : Countable Complex := inj.countable
    exact not_countable_complex Set.countable_univ
  let e := Set.Infinite.natEmbedding _ (inf.sdiff (B.repr 1).support.finite_toSet)
  let j (i : Fin n) : I := (e i.val).val
  have inj : Function.Injective j :=
    fun _ _ h => Fin.val_injective (e.injective (Subtype.ext h))
  have z (i : Fin n) : B.repr 1 (j i) = 0 :=
    Finsupp.notMem_support_iff.mp (e i.val).property.2
  refine Exists.intro (fun i => complexSample X p V (B (j i))) ?_
  intro y t
  let A := Complex.reLm.restrictScalars Rat
  let C (i : Fin n) := (Algebra.linearMap Rat Real).comp (B.coord (j i))
  have cz (i : Fin n) : C i 1 = 0 := by
    change algebraMap Rat Real (B.coord (j i) 1) = 0
    rw [Module.Basis.coord_apply, z, map_zero]
  have delta (k i : Fin n) : C k (B (j i)) = if i = k then 1 else 0 := by
    change algebraMap Rat Real (B.coord (j k) (B (j i))) = _
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [inj.eq_iff]
  let F (i : Fin n) := HSMul.hSMul (t i - A (B (j i))) (C i)
  let L := A + Finset.univ.sum F
  have unit : L 1 = 1 := by
    unfold L
    rw [LinearMap.add_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, cz, smul_zero, Finset.sum_const_zero, add_zero]
    exact Complex.one_re
  refine Exists.elim (extend_reader X p hp V y L unit) fun E hE =>
    Exists.intro E (And.intro hE.1 ?_)
  intro i
  rw [hE.2]
  unfold L
  rw [LinearMap.add_apply, LinearMap.sum_apply,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  next => simp [LinearMap.smul_apply, delta, smul_eq_mul]
  next =>
    intro k _ hk
    simp [LinearMap.smul_apply, delta, Ne.symm hk]

theorem own_generators (x : V) {n : Nat} (s : Fin n -> lowSample X p V) :
    germGenerators X p V x s n := by
  refine Exists.intro s (Exists.intro (fun _ => 0)
    (Exists.intro (fun k j => if k = j then 1 else 0) ?_))
  intro j
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  next =>
    simp [sampleGerm]
    exact map_zero (reduceGerm X p x.val).hom
  next =>
    intro k _ hk
    simp [hk]

end
end LegendreTensor.Hodge
