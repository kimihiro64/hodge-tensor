/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import NerveRecovery

/-!
# Both signed readings on a common dyadic nerve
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

/-- Every sufficiently fine mesh admits an optimal finite cover. A
single geometric return works for every subordinate weight choice. -/
def nerveTerms : Prop :=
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
            (Exists fun m => 1 / (2 : Real)^m < (t / 2) / 2) /\
            forall m : Nat, 1 / (2 : Real)^m < (t / 2) / 2 ->
              Exists fun F => leastChartNet X x H t m F /\
                (Exists fun a => nerveEncoder X x H t m F q a) /\
                Exists fun d => nerveDecoder X x J H i t m F q d /\
                  forall a, nerveEncoder X x H t m F q a ->
                    let u := homologyMap Rat n a w
                    let f := homologyMap Rat n d
                    let first := (readTerm X p hp B C r g).comp f
                    let second := (readTerm X p hp B C r j).comp f
                    Not (u = 0) /\ f u = openHomologyMap n i w /\
                      first u = returnedValue X p B C L r g /\
                      second u = returnedValue X p B C L r j /\
                      first u + second u = 1

include le in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem encode_terms (src : (C : Set (ComplexPoint X)) <= (fullChart X x).source)
    (terms : detectedTerms X p hp b x B C R r g j L) :
    nerveTerms X p hp b x B C R r g j L := by
  let J := Min.min B C
  let n := 2*p-1
  refine Exists.elim terms fun H h => Exists.elim h.2.2 fun i hi =>
    Exists.elim hi fun w hw => Exists.elim hw.2 fun q hq =>
    Exists.elim hq.2.2 fun s hs => Exists.elim hs fun t ht =>
    Exists.elim ht.2 fun back hb => ?_
  have sub : closure (H : Set (ComplexPoint X)) <= (fullChart X x).source :=
    fun _ hy => src (le (h.2.1 hy).2)
  refine Exists.elim (dyadic_chart_net X x H h.1 sub t ht.1.1) fun j0 hj =>
    Exists.elim hj fun F0 seed => ?_
  refine Exists.intro H (And.intro h.1 (And.intro h.2.1 (Exists.intro i
    (Exists.intro w (And.intro hw.1 (Exists.intro q (And.intro hq.1 (And.intro hq.2.1
      (Exists.intro s (Exists.intro t (And.intro ht.1
        (Exists.intro back (And.intro hb.1 (And.intro (Exists.intro j0 seed.1) ?_))))))))))))))
  intro m fine
  refine Exists.elim (chart_net_at X x H h.1 sub t m fine) fun F net => ?_
  have res := recover_nerve X x J H i t m F q net hq.2.1 s ht.1 back hb.1
  refine Exists.elim res.2 fun d hd =>
    Exists.intro F (And.intro net (And.intro res.1 (Exists.intro d (And.intro hd ?_))))
  intro a ha u f first second
  have val : f u = openHomologyMap n i w := DFunLike.congr_fun (hd a ha n) w
  have small (y : H) : Norm.norm (q y - q y) <= t := by
    rw [sub_self, norm_zero]
    exact ht.1.1.le
  refine Exists.elim (hb.2 q small) fun safe old => ?_
  have same : f u = homologyMap Rat n back (homologyMap Rat n (chartMap X H s t q safe) w) :=
    val.trans old.2.1.symm
  have gval := congrArg (readTerm X p hp B C r g) same
  have jval := congrArg (readTerm X p hp B C r j) same
  have total : first u + second u = 1 := by
    change readTerm X p hp B C r g (f u) + readTerm X p hp B C r j (f u) = 1
    rw [same]
    exact old.2.2.2.2
  refine And.intro ?_ (And.intro val (And.intro (gval.trans old.2.2.1)
    (And.intro (jval.trans old.2.2.2.1) total)))
  intro zero
  rw [zero, map_zero, map_zero, zero_add] at total
  exact zero_ne_one total

end
end LegendreTensor.Hodge
