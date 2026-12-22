/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CircleDescent

/-!
# Quotients of regular sections with no poles on the marked circles
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

local macro "readingSpec" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme "\u0393SpecIso")

variable (X : CycleBase) (O : X.left.Opens)

private def readConst (a : Complex) : LocalSection X O :=
  let s := X.hom.appTop ((readingSpec (CommRingCat.of Complex)).inv a)
  X.left.presheaf.map (homOfLE (show O <= Top.top from le_top)).op s

private theorem readConst_value (a : Complex) (z : ComplexPoint X)
    (hz : Membership.mem (Point.overOpen (X := X) O) z) :
    Point.evaluate O (readConst X O a) z = a := by
  let e := readingSpec (CommRingCat.of Complex)
  unfold readConst
  rw [<- Point.evaluate_res (show O <= Top.top from le_top) _ z hz,
    evaluate_top_eq_appTop]
  change e.hom ((CategoryStruct.comp X.hom.appTop z.left.appTop) (e.inv a)) = a
  have triangle : CategoryStruct.comp z.left X.hom =
      CategoryStruct.id (Spec (CommRingCat.of Complex)) := Over.w z
  rw [<- Scheme.Hom.comp_appTop, triangle, Scheme.Hom.id_appTop]
  simp

variable (V : Opens (TopCat.of (ComplexPoint X)))
    (t : ContinuousMap V Complex) (w : ContinuousMap V Real) (r : Real)

abbrev markedRim := Subtype (fun y : V => w y = 0 /\ Norm.norm (t y) = r)

abbrev rimEnds := StoneCech (markedRim X V t w r)

private theorem rim_mem (y : markedRim X V t w r) :
    Membership.mem (Metric.sphere (0 : Complex) r) (t y.val) := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact y.property.2

private def rimValue : ContinuousMap (markedRim X V t w r) (Metric.sphere (0 : Complex) r) :=
  ContinuousMap.mk (fun y => Subtype.mk (t y.val) (rim_mem X V t w r y))
    ((t.continuous.comp continuous_subtype_val).subtype_mk (rim_mem X V t w r))

/-- Retain limiting phase values if the marked circles are not compact. -/
def endPhase : ContinuousMap (rimEnds X V t w r) Complex := by
  let := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Complex) r)
  let u := rimValue X V t w r
  exact ContinuousMap.mk (fun a => (stoneCechExtend u.continuous a).val)
    (continuous_subtype_val.comp (continuous_stoneCechExtend u.continuous))

theorem endPhase_value (y : markedRim X V t w r) :
    endPhase X V t w r (stoneCechUnit y) = t y.val := by
  let := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Complex) r)
  exact congrArg Subtype.val
    (stoneCechExtend_stoneCechUnit (rimValue X V t w r).continuous y)

theorem endPhase_norm (a : rimEnds X V t w r) :
    Norm.norm (endPhase X V t w r a) = r := by
  let := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Complex) r)
  have h := (stoneCechExtend (rimValue X V t w r).continuous a).property
  rw [Metric.mem_sphere, dist_zero_right] at h
  exact h

variable (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)

/-- Evaluate as a ring homomorphism on the actual open. -/
def rimEval (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)
    (y : V) :=
  (Point.evaluationHom O (Subtype.mk y.val (inside y) : Point.OverOpen (X := X) O)).hom

theorem rimEval_value (y : V) (a : LocalSection X O) :
    rimEval X O V inside y a = Point.evaluate O a y.val :=
  Point.evaluationHom_apply O (Subtype.mk y.val (inside y) : Point.OverOpen (X := X) O) a

set_option maxHeartbeats 1200000 in
/-- A reading extends continuously to the compactification. Its
denominator is required to be nonzero only on actual rim points. -/
def rimRatios (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val) :
    Subalgebra Complex (ContinuousMap (rimEnds X V t w r) Complex) where
  carrier := {h | Exists fun f : LocalSection X O => Exists fun g : LocalSection X O =>
    forall y : markedRim X V t w r,
      let e := rimEval X O V inside y.val
      Not (e g = 0) /\ e f = h (stoneCechUnit y) * e g}
  mul_mem' := by
    intro u v hu hv
    refine Exists.elim hu fun a ha => Exists.elim ha fun b hab =>
      Exists.elim hv fun c hc => Exists.elim hc fun d hcd =>
      Exists.intro (a*c) (Exists.intro (b*d) ?_)
    intro y e
    change Not (e (b*d) = 0) /\ e (a*c) = u (stoneCechUnit y) * v (stoneCechUnit y) * e (b*d)
    rw [map_mul, map_mul]
    refine And.intro (mul_ne_zero (hab y).1 (hcd y).1) ?_
    rw [(hab y).2, (hcd y).2, mul_mul_mul_comm]
  add_mem' := by
    intro u v hu hv
    refine Exists.elim hu fun a ha => Exists.elim ha fun b hab =>
      Exists.elim hv fun c hc => Exists.elim hc fun d hcd =>
      Exists.intro (a*d+c*b) (Exists.intro (b*d) ?_)
    intro y e
    change Not (e (b*d) = 0) /\ e (a*d+c*b) =
      (u (stoneCechUnit y) + v (stoneCechUnit y)) * e (b*d)
    rw [map_mul, map_add, map_mul, map_mul]
    refine And.intro (mul_ne_zero (hab y).1 (hcd y).1) ?_
    rw [(hab y).2, (hcd y).2, add_mul, mul_assoc, mul_assoc, mul_comm (e d) (e b)]
  algebraMap_mem' := by
    intro a
    refine Exists.intro (readConst X O a) (Exists.intro 1 ?_)
    intro y e
    change Not (e 1 = 0) /\ e (readConst X O a) = a * e 1
    rw [map_one, mul_one]
    exact And.intro one_ne_zero ((rimEval_value X O V inside _ _).trans
      (readConst_value X O a _ (inside y.val)))

end
end LegendreTensor.Hodge
