/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ComparisonRelations
import LegendreTensor.Mathlib.LinearAlgebra.CyclotomicSeparation

/-!
# One complex functional on all rational classes in a fixed degree
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] (p : Nat)

abbrev FiltrationForm := Module.Dual Complex (DeRhamHypercohomology X (2*p : Nat))

abbrev filtrationSpace := hodgeFiltrationComplexSubmodule X p (2*p : Nat)

/-- Evaluate the form after the rational comparison. -/
def scalarPeriod (f : FiltrationForm X p) :
    LinearMap (RingHom.id Rat) (AmbientClass X (2*p)) Complex :=
  (f.restrictScalars Rat).comp (fieldToDeRhamCohomologyLinear Rat X (2*p))

/-- The form vanishes on the whole complex filtration. The converse is
required only on the image of rational Betti cohomology. -/
def detectsFiltration (f : FiltrationForm X p) : Prop :=
  filtrationSpace X p <= LinearMap.ker f /\
    forall v, scalarPeriod X p f v = 0 ->
      Membership.mem (filtrationSpace X p) (fieldToDeRhamCohomologyLinear Rat X (2*p) v)

variable [IsProjective X.hom]

/-- One of at most twice the rational dimension many roots (one
choice in dimension zero) preserves all rational zero tests jointly. -/
theorem combine_forms (f g : FiltrationForm X p)
    (hf : filtrationSpace X p <= LinearMap.ker f)
    (hg : filtrationSpace X p <= LinearMap.ker g) :
    Exists fun j : Nat => j < Max.max 1 (2*Module.finrank Rat (AmbientClass X (2*p))) /\
      let c := Complex.binaryRoot (j+1)
      let h := f + HSMul.hSMul c g
      filtrationSpace X p <= LinearMap.ker h /\
        LinearMap.ker (scalarPeriod X p h) <= LinearMap.ker (scalarPeriod X p f) /\
        LinearMap.ker (scalarPeriod X p h) <= LinearMap.ker (scalarPeriod X p g) := by
  have dim := ambient_finite X p
  refine Exists.elim (LinearMap.exists_binaryRoot_kernel
    (scalarPeriod X p f) (scalarPeriod X p g)) fun j hj => Exists.intro j (And.intro hj.1 ?_)
  intro c h
  refine And.intro ?_ (And.intro (fun v hv => (hj.2 v hv).1) (fun v hv => (hj.2 v hv).2))
  intro v hv
  change f v + c * g v = 0
  rw [LinearMap.mem_ker.mp (hf hv), LinearMap.mem_ker.mp (hg hv), mul_zero, add_zero]

/-- Minimize the rational kernel before selecting the witness.
Any missed vector admits a second form and hence a strict decrease. -/
theorem detector_exists : Exists fun f => detectsFiltration X p f := by
  classical
  have dim : Module.Finite Rat (AmbientClass X (2*p)) := ambient_finite X p
  let size (f : FiltrationForm X p) := Module.finrank Rat (LinearMap.ker (scalarPeriod X p f))
  have possible : Exists fun n : Nat => Exists fun f : FiltrationForm X p =>
      filtrationSpace X p <= LinearMap.ker f /\ size f = n :=
    Exists.intro (size 0) (Exists.intro 0 (And.intro (by simp) rfl))
  refine Exists.elim (Nat.find_spec possible) fun f hf => Exists.intro f (And.intro hf.1 ?_)
  intro v hv
  by_contra miss
  refine Exists.elim (Submodule.exists_le_ker_of_notMem miss) fun g hg => ?_
  refine Exists.elim (combine_forms X p f g hf.1 hg.2) fun j hj => ?_
  let h := f + HSMul.hSMul (Complex.binaryRoot (j+1)) g
  have hh := hj.2
  have min : size f <= size h := by
    rw [hf.2]
    exact Nat.find_min' possible (Exists.intro h (And.intro hh.1 rfl))
  have rev := (Submodule.eq_of_le_of_finrank_le hh.2.1 min).ge
  exact hg.1 (LinearMap.mem_ker.mp (hh.2.2 (rev (LinearMap.mem_ker.mpr hv))))

end
end LegendreTensor.Hodge
