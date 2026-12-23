/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import SharpRecovery

/-!
# Integral relations of a fixed family of transition lifts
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


variable {n : Nat} (b : outsideImage X p A) (u : Fin n -> outsideImage X p A)

/-- Integer combinations are formed before applying the level test. -/
def liftSum : LinearMap (RingHom.id Int) (Fin n -> Int) (outsideImage X p A) :=
  (Pi.basisFun Int (Fin n)).constr Int (fun i => u i - b)

theorem liftSum_apply (w : Fin n -> Int) :
    liftSum X p A b u w =
      Finset.univ.sum (fun i => HSMul.hSMul (w i) (u i - b)) := by
  let B := Pi.basisFun Int (Fin n)
  have h := congrArg (liftSum X p A b u) (B.sum_repr w)
  rw [map_sum] at h
  simp only [liftSum, B, Pi.basisFun_repr, map_smul, Module.Basis.constr_basis] at h
  exact h.symm

/-- Rows of the residual matrix are integral relations. The complementary
rows are values of a single family of ambient probes. -/
def liftResidual (R : Fin n -> Fin n -> Int) : Prop :=
  (forall i, liftSum X p A b u (R i) = 0) /\
    Exists fun L : Fin n -> LinearMap (RingHom.id Rat) (outsideImage X p A) Real =>
      forall i j, L j (u i - b) + (R i j : Real) = if i = j then 1 else 0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4500 in
theorem lift_residual_exists :
    Exists fun R : Fin n -> Fin n -> Int => liftResidual X p A b u R := by
  let S := liftSum X p A b u
  have ft := Module.Finite.range S
  have tf : Module.IsTorsionFree Int (outsideImage X p A) := Module.IsTorsionFree.trans Rat
  have free : Module.Free Int (LinearMap.range S) := Module.free_of_finite_type_torsion_free'
  refine Exists.elim (LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_rangeRestrict S)) fun g hg => ?_
  let B := Pi.basisFun Int (Fin n)
  let T (i : Fin n) := S.rangeRestrict (B i)
  let R (i : Fin n) := B i - g (T i)
  refine Exists.intro R (And.intro ?_ ?_)
  next =>
    intro i
    have eq : S.rangeRestrict (g (T i)) = T i := DFunLike.congr_fun hg _
    change S (B i - g (T i)) = 0
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val eq).symm
  next =>
    let a := AddCommGrpCat.ofHom (LinearMap.range S).subtype.toAddMonoidHom
    have mono : Mono a := (AddCommGrpCat.mono_iff_injective a).mpr Subtype.val_injective
    let h (j : Fin n) := AddCommGrpCat.ofHom ((Int.castAddHom Real).comp
      (((LinearMap.proj j).comp g).toAddMonoidHom))
    let L (j : Fin n) := (CategoryTheory.Injective.factorThru (h j) a).hom.toRatLinearMap
    have eval (j : Fin n) (t : LinearMap.range S) : L j t.val = (g t j : Real) :=
      congrArg (fun k : Quiver.Hom (AddCommGrpCat.of (LinearMap.range S))
        (AddCommGrpCat.of Real) => k t) (CategoryTheory.Injective.comp_factorThru (h j) a)
    refine Exists.intro L ?_
    intro i j
    have eq : (T i).val = u i - b :=
      B.constr_basis Int (fun k => u k - b) i
    have value : L j (u i - b) = (g (T i) j : Real) := by
      exact (congrArg (L j) eq).symm.trans (eval j (T i))
    rw [value]
    change (g (T i) j : Real) + ((B i j - g (T i) j : Int) : Real) = _
    rw [Int.cast_sub, add_comm, sub_add_cancel]
    simp [B, Pi.basisFun_apply, Pi.single_apply, eq_comm]

end
end LegendreTensor.Hodge
