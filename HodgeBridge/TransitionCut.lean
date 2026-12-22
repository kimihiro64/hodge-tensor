/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TransitionClass

/-!
# Construct an algebraic support from local transition data
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (A : Closeds X.left) (z : X.left)

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))
    (x : ComplexPoint X)

variable (maximal : maximalQuiet X p v A z U)

/-- A uniform fit on the two signs is enough. The decoder may
depend on the point and the finite family but is fixed before
the boundary is given. -/
def linkFit (a : linkClass X p (Min.min V U)) : Prop :=
  Exists fun n : Nat => Exists fun M : Fin n -> Type =>
  Exists fun F : forall i, OpenGroup (2*p-1) (Min.min V U) -> M i =>
    (forall i, blindAfter X p z U V x (F i)) /\
    Exists fun decode : (forall i, M i) -> Complex =>
      forall w : OpenGroup (2*p-1) (Min.min V U),
        let t := linkDual X p (Min.min V U) a w
        t = 1 \/ t = -1 -> Norm.norm (decode (fun i => F i w) - (t : Complex)) < 1

/-- Two possible local inputs. Splitting only needs to hold
after shrinking and deleting a proper part of the stratum. -/
def linkRepair (a : linkClass X p (Min.min V U)) : Prop :=
  (Exists fun P => genericPatch X z x P /\ Exists fun le : P <= V =>
    splitOnPatch X p U V a P le) \/ linkFit X p z U V x a

set_option maxHeartbeats 1400000 in
include maximal in
theorem full_no_split (full : fullGerm X A z U x)
    (a : linkClass X p (Min.min V U)) (read : readsTransition X p v hp U V a)
    (P : Opens (TopCat.of (ComplexPoint X))) (patch : genericPatch X z x P)
    (le : P <= V) : Not (splitOnPatch X p U V a P le) := by
  intro split
  have zero := quiet_of_split X p v hp U V a read P le split
  let D := Min.min P (outside X A)
  have sub : Max.max D U <= Max.max P U := sup_le_sup inf_le_left le_rfl
  have back : Max.max D U <= U :=
    maximal.2.2.2 _ le_sup_right (sup_le inf_le_right maximal.2.1)
      (quietOn.shrink X p v zero sub)
  refine Exists.elim (genericPatch.hit X A z U x full patch) fun y hy =>
    hy.2.2 (back (Or.inl (And.intro hy.1 hy.2.1)))

set_option maxHeartbeats 1500000 in
include maximal in
theorem full_no_repair (full : fullGerm X A z U x) (hx : Membership.mem V x)
    (a : linkClass X p (Min.min V U)) (read : readsTransition X p v hp U V a) :
    Not (linkRepair X p z U V x a) := by
  intro data
  refine Or.elim data (fun split => ?_) (fun fit => ?_)
  next =>
    exact Exists.elim split fun P h => Exists.elim h.2 fun le hs =>
      full_no_split X p v A z hp U V x maximal full a read P h.1 le hs
  next =>
    refine Exists.elim (observer_after_deletions X p v A z U maximal x full) fun b hb =>
      Exists.elim fit fun n hn => Exists.elim hn fun M hm => Exists.elim hm fun F hf =>
      Exists.elim hf.2 fun decode good =>
      Exists.elim (link_collision X p v A z hp U V x hx F hf.1 b hb.2.1 hb.2.2
        (linkDual X p (Min.min V U) a) read) fun w hw => ?_
    exact Or.elim (hw.2.2.2.2 decode)
      (fun h => (not_lt_of_ge h) (good w (Or.inl hw.2.1)))
      (fun h => (not_lt_of_ge h) (good (-w) (Or.inr hw.2.2.1)))

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4800 in
include maximal in
/-- There is no uniformity requirement across different points.
The conclusion removes the specified unit on the original open. -/
theorem support_from_local_transitions (k : Nat) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)
    (data : forall y : ComplexPoint X,
      Exists fun W : Opens (TopCat.of (ComplexPoint X)) => Membership.mem W y /\
        Exists fun a : linkClass X p (Min.min W U) =>
          readsTransition X p v hp U W a /\ linkRepair X p z U W y a) :
    Exists fun D : Closeds X.left =>
      D <= pointClosed X z /\ codimAtLeast X (k+1) D /\
      vanishesOff X p v (Max.max A D) /\
      Module.finrank Rat (outsideImage X p (Max.max A D)) <
        Module.finrank Rat (outsideImage X p A) /\
      (k+1 = p ->
        let x := patchPush X p A u
        Exists fun y : X.left => Membership.mem (D : Set X.left) y /\
          Exists fun h : Order.coheight y = p => Not (componentPeriod X p y h x = 0) /\
            scalarRepair X p x /\ patchSaving X p x) := by
  apply carrier_drop X p v A z U k hz maximal u unit
  intro y full
  exact Exists.elim (data y) fun W h => Exists.elim h.2 fun a ha =>
    full_no_repair X p v A z hp U W y maximal full h.1 a ha.1 ha.2

end
end LegendreTensor.Hodge
