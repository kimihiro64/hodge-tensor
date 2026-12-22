/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PoleReadings

/-!
# Link measurements from regular sections with finitely many omitted values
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

variable (thin : thinCarrier X p v A z U) (full : fullGerm X A z U x)
    (hx : Membership.mem V x) {n : Nat} (q : ContinuousMap V (ProbeSpace n))
    (K : Set (ProbeSpace n))
    (miss : forall y, Not (Membership.mem K (overlapTuple X n V q U y)))

/-- The tuple only needs to miss K on the overlap. In particular
there is no assumption of a positive distance from K. -/
def sectionLink :=
  homologyMap Rat (2*p-1) (exteriorMap (overlapTuple X n V q U) K miss)

set_option maxHeartbeats 1600000 in
include thin full hx miss in
private theorem avoid_finite (finite : K.Finite)
    (levels : forall i, closedLevels X V (fun y => q y i)) :
    Exists fun C : Closeds X.left => Not (Membership.mem (C : Set X.left) z) /\
      forall y : V, Membership.mem K (q y) ->
        Membership.mem (C : Set X.left) (Point.underlying (X := X) y.val) := by
  classical
  refine Exists.elim (full V hx Bot.bot (fun h => h)) fun y hy =>
    Exists.elim (thin.2 y hy.2.1 V hy.1) fun a ha => ?_
  let b : V := Subtype.mk a ha.1
  have free : Not (Membership.mem K (q b)) :=
    miss (Subtype.mk a (And.intro ha.1 ha.2.1))
  have single (c : ProbeSpace n) (hc : Membership.mem K c) :
      Exists fun C : Closeds X.left => Not (Membership.mem (C : Set X.left) z) /\
        forall t : V, q t = c ->
          Membership.mem (C : Set X.left) (Point.underlying (X := X) t.val) := by
    have diff : Exists fun i => Not (q b i = c i) := by
      by_contra! same
      apply free
      rw [show q b = c from funext same]
      exact hc
    refine Exists.elim diff fun i hi => Exists.elim (levels i (c i))
      fun D hd => Exists.intro D (And.intro ?_ ?_)
    next =>
      intro h
      have sub : pointClosed X z <= D :=
        closure_minimal (Set.singleton_subset_iff.mpr h) D.isClosed
      exact hi ((hd b).mp (sub ha.2.2))
    next => exact fun t e => (hd t).mpr (congrFun e i)
  have pick (c : K) := single c.val c.property
  let C (c : K) := (pick c).choose
  have avoid (s : Finset K) :
      Not (Membership.mem ((s.sup C : Closeds X.left) : Set X.left) z) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact fun h => h
    | @insert a s _ ih =>
      rw [Finset.sup_insert]
      exact fun h => Or.elim h (pick a).choose_spec.1 ih
  let := finite.fintype
  refine Exists.intro (Finset.univ.sup C) (And.intro (avoid _) ?_)
  intro t ht
  let c : K := Subtype.mk (q t) ht
  have le : C c <= Finset.univ.sup C := Finset.le_sup (Finset.mem_univ c)
  exact le ((pick c).choose_spec.2 t rfl)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4800 in
include thin full hx in
/-- A finite omitted set of values in any tuple dimension can
be removed by one admissible cut, even when some of those values
are limits of evaluations on the overlap. -/
theorem section_link_blind (finite : K.Finite) (regular : fromSections X V n q) :
    blindAfter X p z U V x (sectionLink X p U V q K miss) := by
  refine Exists.elim (avoid_finite X p v A z U V x thin full hx q K miss finite
    (sectionTuple_levels X V n q regular)) fun C hc => ?_
  let P := Min.min V (outside X C)
  have patch : genericPatch X z x P :=
    Exists.intro V (And.intro hx (Exists.intro C (And.intro hc.1 le_rfl)))
  refine Exists.intro P (And.intro patch (Exists.intro inf_le_left ?_))
  intro D h y die _
  let Y := TopCat.of (ComplexPoint X)
  let dv : D <= V := h.trans inf_le_left
  let k := (Opens.toTopCat Y).map (homOfLE (show Min.min D U <= Min.min V U from
    inf_le_inf dv le_rfl))
  let l := (Opens.toTopCat Y).map (homOfLE (show Min.min D U <= D from inf_le_left))
  let qd : ContinuousMap ((Opens.toTopCat Y).obj D) (ProbeSpace n) :=
    q.comp (ContinuousMap.mk (fun y : D => Subtype.mk y.val (dv y.property))
      (continuous_subtype_val.subtype_mk _))
  have safe (a : (Opens.toTopCat Y).obj D) : Not (Membership.mem K (qd a)) :=
    fun bad => (h a.property).2.2 (hc.2 (Subtype.mk a.val (dv a.property)) bad)
  let f := exteriorMap (overlapTuple X n V q U) K miss
  let g := exteriorMap qd K safe
  have agree : CategoryStruct.comp k f = CategoryStruct.comp l g := by
    apply TopCat.ext
    intro a
    apply Subtype.ext
    rfl
  have eq := congrArg (homologyMap Rat (2*p-1)) agree
  rw [homologyMap_comp, homologyMap_comp] at eq
  rw [map_zero]
  exact (DFunLike.congr_fun eq y).trans
    ((congrArg (homologyMap Rat (2*p-1) g) die).trans (map_zero _))

end
end LegendreTensor.Hodge
