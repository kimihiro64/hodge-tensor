/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Category.Grp.Injective
import OpenReading

/-!
# Extend the forced rational values on the restricted ambient image
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (A : Closeds X.left) (z : X.left)
    (S : PatchOpen X) (b : PeriodDomain X p)

/-- The arrows on S which acquire an ambient representative
after an allowed cut form a subgroup before any extension. -/
def ambientAfter : AddSubgroup (EvenReading X p S) where
  carrier := {f | Exists fun v => representsAfter X p A z S f v}
  zero_mem' := Exists.intro 0 (representsAfter.zero X p A z S)
  add_mem' := by
    intro f g hf hg
    refine Exists.elim hf fun v hv => Exists.elim hg fun w hw =>
      Exists.intro (v+w) (representsAfter.add X p A z S hv hw)
  neg_mem' := by
    intro f hf
    refine Exists.elim hf fun v hv => Exists.intro (0-v) ?_
    have h := representsAfter.sub X p A z S (representsAfter.zero X p A z S) hv
    rw [zero_sub] at h
    exact h

variable (mem : Membership.mem (allCuts X p A z S) b)

/-- Only the values on the subgroup are prescribed. -/
def calibrated (L : AddMonoidHom (EvenReading X p S) Rat) : Prop :=
  forall f v, representsAfter X p A z S f v -> L f = rationalPeriod X p v b

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5500 in
include mem in
private theorem partial_reading :
    Exists fun L : AddMonoidHom (ambientAfter X p A z S) Rat =>
      forall f : ambientAfter X p A z S, forall v, representsAfter X p A z S f.val v ->
        L f = rationalPeriod X p v b := by
  let G := ambientAfter X p A z S
  have src (f : G) : Exists fun v => representsAfter X p A z S f.val v := f.property
  let r (f : G) := rationalPeriod X p (src f).choose b
  have eval (f : G) (v) (hv : representsAfter X p A z S f.val v) :
      r f = rationalPeriod X p v b :=
    representsAfter.unique X p A z S b mem (src f).choose_spec hv
  let L : AddMonoidHom G Rat :=
    { toFun := r
      map_zero' := by
        rw [eval 0 0 (representsAfter.zero X p A z S), map_zero, LinearMap.zero_apply]
      map_add' := by
        intro f g
        have both := representsAfter.add X p A z S (src f).choose_spec (src g).choose_spec
        refine (eval (f+g) ((src f).choose + (src g).choose) both).trans ?_
        change rationalPeriod X p ((src f).choose + (src g).choose) b =
          rationalPeriod X p (src f).choose b + rationalPeriod X p (src g).choose b
        rw [map_add, LinearMap.add_apply] }
  exact Exists.intro L eval

set_option maxHeartbeats 1500000 in
include mem in
/-- Divisibility of the rationals supplies an additive extension.
No continuity, height or operator norm bound is asserted. -/
theorem choose_calibrated :
    Exists fun L => calibrated X p A z S b L := by
  refine Exists.elim (partial_reading X p A z S b mem) fun T ht => ?_
  let G := ambientAfter X p A z S
  have inj : Function.Injective G.subtype := fun _ _ h => Subtype.ext h
  refine Exists.elim ((Module.Baer.of_divisible Rat).extension_property_addMonoidHom
    G.subtype inj T) fun L extend => Exists.intro L ?_
  intro f v hv
  let g : G := Subtype.mk f (Exists.intro v hv)
  exact (DFunLike.congr_fun extend g).trans (ht g v hv)

variable {L : AddMonoidHom (EvenReading X p S) Rat}

theorem calibrated.value (c : calibrated X p A z S b L) (v : AmbientClass X (2*p)) :
    L (rationalArrow X p S v) = rationalPeriod X p v b :=
  c _ v (representsAfter.ambient X p A z S v)

theorem calibrated.dies (c : calibrated X p A z S b L) (f : EvenReading X p S)
    (D : Closeds X.left) (hd : stratumCut X z D)
    (zero : CategoryStruct.comp (openIn X (inf_le_left : cutOpen X A S D <= S)) f = 0) :
    L f = 0 := by
  have h : representsAfter X p A z S f 0 :=
    Exists.intro D (And.intro hd (zero.trans (rationalArrow_zero X p _).symm))
  rw [c f 0 h, map_zero, LinearMap.zero_apply]

end
end LegendreTensor.Hodge
