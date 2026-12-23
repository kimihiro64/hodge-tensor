/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import NerveDetection

/-!
# The ambient directions that survive cuts and require both opens
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (A : Closeds X.left) (z : X.left) (U V : PatchOpen X)

def sideDirections : Submodule Rat (PeriodDomain X p) :=
  Max.max (LinearMap.range (openHomologyMap (2*p) (show U <= Top.top from le_top)))
    (LinearMap.range (openHomologyMap (2*p) (show V <= Top.top from le_top)))

/-- Take the image in the ambient quotient after intersecting over
cuts. In particular the target does not vary with a later deletion. -/
def persistentDirections :=
  Submodule.map (sideDirections X p U V).mkQ (allCuts X p A z (Max.max U V))

theorem persistent_finite : FiniteDimensional Rat (persistentDirections X p A z U V) := by
  have fin : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  unfold persistentDirections
  infer_instance

abbrev ambientProjection :=
  LinearMap (RingHom.id Rat) (PeriodDomain X p) (persistentDirections X p A z U V)

def projectsDirections (P : ambientProjection X p A z U V) : Prop :=
  sideDirections X p U V <= LinearMap.ker P /\
  forall b, Membership.mem (allCuts X p A z (Max.max U V)) b ->
    (P b).val = (sideDirections X p U V).mkQ b

set_option maxHeartbeats 1100000 in
/-- Choose a single projection for all later cuts. Only its values on
the sum of the persistent image and the two side images are prescribed. -/
theorem project_directions :
    Exists fun P => projectsDirections X p A z U V P := by
  let Q := persistentDirections X p A z U V
  let q := (sideDirections X p U V).mkQ
  let idQ : LinearMap (RingHom.id Rat) Q Q := LinearMap.id
  refine Exists.elim (LinearMap.exists_extend idQ) fun f hf =>
    Exists.intro (f.comp q) (And.intro ?_ ?_)
  next =>
    intro b hb
    have h : q b = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hb
    exact LinearMap.mem_ker.mpr ((congrArg f h).trans (map_zero f))
  next =>
    intro b hb
    have h : Membership.mem Q (q b) := Exists.intro b (And.intro hb rfl)
    have eq : f (q b) = (Subtype.mk (q b) h : Q) :=
      DFunLike.congr_fun hf (Subtype.mk (q b) h)
    exact congrArg Subtype.val eq

set_option maxHeartbeats 1200000 in
/-- A period vanishing on the two sides and taking value one on a
persistent direction prevents its projected value from vanishing. -/
theorem persistent_unit (v : AmbientClass X (2*p))
    (left : quietOn X p v U) (right : quietOn X p v V)
    (b : PeriodDomain X p) (hb : Membership.mem (allCuts X p A z (Max.max U V)) b)
    (one : rationalPeriod X p v b = 1)
    (P : ambientProjection X p A z U V) (proj : projectsDirections X p A z U V P) :
    Not (P b = 0) := by
  have kills : sideDirections X p U V <= LinearMap.ker (rationalPeriod X p v) := by
    refine sup_le ?_ ?_
    next =>
      intro c hc
      refine Exists.elim hc fun d hd => ?_
      rw [<- hd]
      exact LinearMap.mem_ker.mpr (left d)
    next =>
      intro c hc
      refine Exists.elim hc fun d hd => ?_
      rw [<- hd]
      exact LinearMap.mem_ker.mpr (right d)
  intro zero
  have h : (sideDirections X p U V).mkQ b = 0 :=
    (proj.2 b hb).symm.trans (congrArg Subtype.val zero)
  have mem := (Submodule.Quotient.mk_eq_zero (sideDirections X p U V)).mp h
  exact zero_ne_one ((LinearMap.mem_ker.mp (kills mem)).symm.trans one)

end
end LegendreTensor.Hodge
