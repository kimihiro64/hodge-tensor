/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import SliceDescent

/-!
# Maximal opens on which the original rational period vanishes
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (A : Closeds X.left) (z : X.left)

/-- The entire restriction to an analytic open vanishes. -/
def quietOn (U : Opens (TopCat.of (ComplexPoint X))) : Prop :=
  forall d, rationalPeriod X p v
    (openHomologyMap (2*p) (show U <= Top.top from le_top) d) = 0

theorem quietOn.shrink {U V : Opens (TopCat.of (ComplexPoint X))}
    (quiet : quietOn X p v V) (le : U <= V) : quietOn X p v U := by
  intro d
  exact (congrArg (rationalPeriod X p v)
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) le le_top) d)).trans
      (quiet (openHomologyMap (2*p) le d))

/-- The remaining set is relatively closed inside the original open.
Any proper enlargement within that open restores a nonzero period. -/
def maximalQuiet (U : Opens (TopCat.of (ComplexPoint X))) : Prop :=
  away X A z <= U /\ U <= outside X A /\ quietOn X p v U /\
    forall W, U <= W -> W <= outside X A -> quietOn X p v W -> W <= U

set_option maxHeartbeats 1400000 in
/-- Singular cycles on the directed union need only finitely many
members. This works even if the open complement is noncompact. -/
theorem maximal_quiet (off : vanishesOff X p v (Max.max A (pointClosed X z))) :
    Exists fun U => maximalQuiet X p v A z U := by
  let Q := Subtype (fun U : Opens (TopCat.of (ComplexPoint X)) =>
    away X A z <= U /\ U <= outside X A /\ quietOn X p v U)
  have start : quietOn X p v (away X A z) :=
    fun d => off _ (Exists.intro d rfl)
  have first : Nonempty Q := Nonempty.intro (Subtype.mk (away X A z)
    (And.intro le_rfl (And.intro (away_le X A z) start)))
  have bound (c : Set Q) (chain : IsChain (fun x y => x <= y) c) (ne : c.Nonempty) :
      BddAbove c := by
    have ni : Nonempty c := ne.to_subtype
    let B (i : c) := i.val.val
    let R := iSup B
    have cover (y) (hy : Membership.mem R y) :
        Membership.mem (away X A z) y \/ Exists fun i => Membership.mem (B i) y :=
      Or.inr (Opens.mem_iSup.mp hy)
    have dir : Directed (fun x y => x <= y) B := by
      intro i j
      refine Exists.elim (chain.directedOn _ i.property _ j.property) fun a ha =>
        Exists.intro (Subtype.mk a ha.1) (And.intro ha.2.1 ha.2.2)
    have low : away X A z <= R :=
      ni.elim fun i => i.val.property.1.trans (le_iSup B i)
    have high : R <= outside X A := iSup_le fun i => i.val.property.2.1
    have zero : quietOn X p v R := by
      intro d
      refine Exists.elim (finite_open_carrier (Y := TopCat.of (ComplexPoint X))
        low (le_iSup B) cover (2*p) d) fun s hs => Exists.elim hs fun a ha =>
        Exists.elim (dir.finset_le s) fun i hi => ?_
      have le : addPatches (away X A z) B s <= B i :=
        sup_le i.val.property.1 (Finset.sup_le hi)
      have part := quietOn.shrink X p v i.val.property.2.2 le
      rw [<- ha]
      exact (congrArg (rationalPeriod X p v) (DFunLike.congr_fun
        (openHomologyMap_comp (2*p) (patches_le low (le_iSup B) s) le_top) a).symm).trans
          (part a)
    refine Exists.intro (Subtype.mk R (And.intro low (And.intro high zero))) ?_
    intro a ha
    exact le_iSup B (Subtype.mk a ha)
  refine Exists.elim (zorn_le_nonempty bound) fun a ha =>
    Exists.intro a.val (And.intro a.property.1 (And.intro a.property.2.1
      (And.intro a.property.2.2 ?_)))
  intro W h i q
  let b : Q := Subtype.mk W (And.intro (a.property.1.trans h) (And.intro i q))
  exact ha (show a <= b from h)

end
end LegendreTensor.Hodge
