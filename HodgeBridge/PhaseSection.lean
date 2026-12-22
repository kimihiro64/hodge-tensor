/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CoordinateProbe

/-!
# One regular equation from simultaneous circle samples
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

local macro "phaseSpec" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme "\u0393SpecIso")

variable (X : CycleBase) (O : X.left.Opens)

private def scalarSection (a : Complex) : LocalSection X O :=
  let s := X.hom.appTop ((phaseSpec (CommRingCat.of Complex)).inv a)
  X.left.presheaf.map (homOfLE (show O <= Top.top from le_top)).op s

private theorem scalar_value (a : Complex) (z : ComplexPoint X)
    (hz : Membership.mem (Point.overOpen (X := X) O) z) :
    Point.evaluate O (scalarSection X O a) z = a := by
  let e := phaseSpec (CommRingCat.of Complex)
  unfold scalarSection
  rw [<- Point.evaluate_res (show O <= Top.top from le_top) _ z hz,
    evaluate_top_eq_appTop]
  change e.hom ((CategoryStruct.comp X.hom.appTop z.left.appTop) (e.inv a)) = a
  have triangle : CategoryStruct.comp z.left X.hom =
      CategoryStruct.id (Spec (CommRingCat.of Complex)) := Over.w z
  rw [<- Scheme.Hom.comp_appTop, triangle, Scheme.Hom.id_appTop]
  simp

variable (V : Opens (TopCat.of (ComplexPoint X)))
    (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)

variable (t : ContinuousMap V Complex) (w : ContinuousMap V Real) (r : Real)
    {n : Nat} (s : Fin n -> LocalSection X O)

/-- Correct the phase of all sections by the same conjugate coordinate.
A single functional must work on this entire set. -/
def phaseSamples : Set (Fin n -> Complex) :=
  Set.image (fun y : V => HSMul.hSMul (starRingEnd Complex (t y))
    (fun i => Point.evaluate O (s i) y.val)) {y | w y = 0 /\ Norm.norm (t y) = r}

private def combine (L : StrongDual Complex (Fin n -> Complex)) : LocalSection X O :=
  Finset.univ.sum (fun i => s i * scalarSection X O (L (fun j => if i = j then 1 else 0)))

set_option maxHeartbeats 850000 in
include inside in
private theorem evaluate_combine (L : StrongDual Complex (Fin n -> Complex)) (y : V) :
    Point.evaluate O (combine X O s L) y.val =
      L (fun i => Point.evaluate O (s i) y.val) := by
  let m : Point.OverOpen (X := X) O := Subtype.mk y.val (inside y)
  let h := (Point.evaluationHom O m).hom
  have eq (a : LocalSection X O) : Point.evaluate O a y.val = h a :=
    (Point.evaluationHom_apply O m a).symm
  rw [eq, combine, map_sum]
  refine Eq.trans ?_ (LinearMap.pi_apply_eq_sum_univ L.toLinearMap
    (fun i => Point.evaluate O (s i) y.val)).symm
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, <- eq, <- eq, scalar_value X O _ _ (inside y)]
  rfl

set_option maxHeartbeats 1300000 in
include inside in
/-- Separate the whole set of phase samples before choosing the
coefficients. The result is an actual section on the given open. -/
theorem common_phase
    (sep : Not (Membership.mem (closure (convexHull Real (phaseSamples X O V t w r s))) 0)) :
    Exists fun f : LocalSection X O => Exists fun d : Real => 0 < d /\
      forall y : V, w y = 0 -> Norm.norm (t y) = r ->
        d < (Point.evaluate O f y.val * starRingEnd Complex (t y)).re := by
  let S := phaseSamples X O V t w r s
  let K := closure (convexHull Real S)
  have cut : Exists fun L : StrongDual Complex (Fin n -> Complex) => Exists fun d : Real =>
      RCLike.re (L 0) < d /\ forall b, Membership.mem K b -> d < RCLike.re (L b) :=
    RCLike.geometric_hahn_banach_point_closed (convex_convexHull Real S).closure
      isClosed_closure sep
  refine Exists.elim cut fun L hl => Exists.elim hl fun d hd =>
    Exists.intro (combine X O s L) (Exists.intro d (And.intro ?_ ?_))
  next => simpa only [map_zero] using hd.1
  intro y hy he
  let a := fun i => Point.evaluate O (s i) y.val
  have mem : Membership.mem K (HSMul.hSMul (starRingEnd Complex (t y)) a) :=
    subset_closure (subset_convexHull Real S (Exists.intro y (And.intro (And.intro hy he) rfl)))
  have hit := hd.2 _ mem
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, RCLike.re_to_complex, mul_comm] at hit
  rw [evaluate_combine X O V inside s L y]
  exact hit

end
end LegendreTensor.Hodge
