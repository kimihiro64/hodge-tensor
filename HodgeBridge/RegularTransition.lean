/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CompactDetector

/-!
# Recovering the two signed transition values on a finite union of balls
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (b : PeriodDomain X p)
    (x : ComplexPoint X) (B C R : PatchOpen X) (le : R <= C)
    (r : OddReturn X p) (g j : OnMeeting X B C (OddForms X p))
    (L : AddMonoidHom (EvenReading X p (Max.max B C)) Rat)

/-- A fixed geometric map back to the original overlap reads both
terms on the same perturbed image. The error tolerance is positive
and is fixed before the perturbation. -/
def detectedTerms : Prop :=
  let J := Min.min B C
  let n := 2*p-1
  Exists fun H : PatchOpen X =>
    IsCompact (closure (H : Set (ComplexPoint X))) /\
    closure (H : Set (ComplexPoint X)) <= ((Min.min B R : PatchOpen X) : Set (ComplexPoint X)) /\
    Exists fun i : H <= J => Exists fun w : OpenGroup n H =>
      linkLift X p hp C B b (openHomologyMap n i w) /\
      Exists fun q : ContinuousMap H (chartSpace X) =>
        fromSections X H (dim X.left) q /\
        (forall y : H, q y = fullChart X x y.val) /\
        Exists fun s => Exists fun t => buffered X x J H s t /\
          Exists fun back => chartRecovery X J H i s t q back /\
            forall a : ContinuousMap H (chartSpace X), (forall y, Norm.norm (a y - q y) <= t) ->
              Exists fun safe : forall y, Membership.mem (chartWindow X s t) (a y) =>
                let u := homologyMap Rat n (chartMap X H s t a safe) w
                let f := homologyMap Rat n back
                let first := (readTerm X p hp B C r g).comp f
                let second := (readTerm X p hp B C r j).comp f
                Not (u = 0) /\ f u = openHomologyMap n i w /\
                first u = returnedValue X p B C L r g /\
                second u = returnedValue X p B C L r j /\
                first u + second u = 1

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5600 in
theorem detect_terms (src : (C : Set (ComplexPoint X)) <= (fullChart X x).source)
    (terms : compactTerms X p hp b B C R le r g j L) :
    detectedTerms X p hp b x B C R r g j L := by
  let J := Min.min B C
  let n := 2*p-1
  refine Exists.elim terms fun H h => Exists.elim h.2.2 fun i hi =>
    Exists.elim hi fun w hw => ?_
  let inc : H <= J := i.trans (inf_le_inf le_rfl le)
  have sub : (J : Set (ComplexPoint X)) <= (fullChart X x).source := fun _ y => src y.2
  have inside : closure (H : Set (ComplexPoint X)) <= (J : Set (ComplexPoint X)) := by
    intro y hy
    have a := h.2.1 hy
    exact And.intro a.1 (le a.2)
  refine Exists.elim (recover_in_chart X x J H inc sub h.1 inside) fun q hq =>
    Exists.elim hq.2.2 fun s hs => Exists.elim hs fun t ht =>
    Exists.elim ht.2 fun back recov => ?_
  refine Exists.intro H (And.intro h.1 (And.intro h.2.1 (Exists.intro inc
    (Exists.intro w (And.intro hw.1 (Exists.intro q (And.intro hq.1 (And.intro hq.2.1
      (Exists.intro s (Exists.intro t (And.intro ht.1
        (Exists.intro back (And.intro recov ?_)))))))))))))
  intro a small
  refine Exists.elim (detect_in_chart X J H inc n w hw.2.1 s t q back recov a small)
    fun safe res => Exists.intro safe ?_
  intro u f first second
  have a1 : first u = readTerm X p hp B C r g (openHomologyMap n inc w) :=
    res.2.2 (readTerm X p hp B C r g)
  have a2 : second u = readTerm X p hp B C r j (openHomologyMap n inc w) :=
    res.2.2 (readTerm X p hp B C r j)
  refine And.intro res.1 (And.intro res.2.1 (And.intro (a1.trans hw.2.2.1)
    (And.intro (a2.trans hw.2.2.2.1) ?_)))
  rw [a1, a2]
  exact hw.2.2.2.2.1

end
end LegendreTensor.Hodge
