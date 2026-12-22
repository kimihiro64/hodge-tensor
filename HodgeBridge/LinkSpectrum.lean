/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CoordinateAction

/-!
# Algebraic support from finite dimensional coordinate actions
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

variable (A : Closeds X.left) (z : X.left) (a : linkClass X p (Min.min V U))

/-- Only a scalar coordinate varying on the stratum is needed.
Neither the set of levels nor defining equations of a support
are part of the input. -/
def coordinateChart : Prop :=
  Exists fun O : X.left.Opens =>
    (forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val) /\
    Exists fun s : LocalSection X O =>
      let f := fun y : V => Point.evaluate O s y.val
      (forall c : Complex, Exists fun y : V =>
        Membership.mem (cycleComponentSupport X z) y.val /\ Not (f y = c)) /\
      Exists fun b => readsTransition X p v hp U V b /\
        Exists fun m : Nat => Exists fun R => Exists fun L : Module.End Complex (Fin m -> Complex) =>
          actsOnLinks X p U V A b R L f

variable (maximal : maximalQuiet X p v A z U)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
include maximal in
/-- The actual chart cut is a union of at most m closed levels.
Every level misses the generic point of the stratum. -/
theorem coordinate_cut (O : X.left.Opens)
    (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)
    (s : LocalSection X O)
    (varies : forall c : Complex, Exists fun y : V =>
      Membership.mem (cycleComponentSupport X z) y.val /\ Not (Point.evaluate O s y.val = c))
    (read : readsTransition X p v hp U V a)
    {m : Nat} (R : LinearMap (RingHom.id Rat) (OpenGroup (2*p-1) (Min.min V U))
      (Fin m -> Complex)) (L : Module.End Complex (Fin m -> Complex))
    (act : actsOnLinks X p U V A a R L (fun y => Point.evaluate O s y.val)) :
    Exists fun K : Finset Complex => K.card <= m /\
      Exists fun C : Complex -> Closeds X.left =>
        (forall c, Not (Membership.mem (C c : Set X.left) z) /\
          forall y : V, Membership.mem (C c : Set X.left) (Point.underlying (X := X) y.val) <->
            Point.evaluate O s y.val = c) /\
        Not (Membership.mem ((K.sup C : Closeds X.left) : Set X.left) z) /\
        forall y : V, Membership.mem (exceptionSet X A U) y.val ->
          Membership.mem ((K.sup C : Closeds X.left) : Set X.left)
            (Point.underlying (X := X) y.val) := by
  classical
  refine Exists.elim (transition_levels X p v hp U V A z a R L maximal read _ act) fun K hk => ?_
  let levels := section_levels X O V inside s
  let C (c : Complex) := (levels c).choose
  have avoid (c : Complex) : Not (Membership.mem (C c : Set X.left) z) := by
    intro h
    have sub : pointClosed X z <= C c := closure_minimal (Set.singleton_subset_iff.mpr h)
      (C c).isClosed
    exact Exists.elim (varies c) fun y hy => hy.2 (((levels c).choose_spec y).mp (sub hy.1))
  have safe (S : Finset Complex) :
      Not (Membership.mem ((S.sup C : Closeds X.left) : Set X.left) z) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact fun h => h
    | @insert c S _ ih =>
      rw [Finset.sup_insert]
      exact fun h => Or.elim h (avoid c) ih
  refine Exists.intro K (And.intro hk.1 (Exists.intro C (And.intro
    (fun c => And.intro (avoid c) (levels c).choose_spec) (And.intro (safe K) ?_))))
  intro y hy
  have le : C (Point.evaluate O s y.val) <= K.sup C := Finset.le_sup (hk.2 y hy)
  exact le (((levels _).choose_spec y).mpr rfl)

def coordinateAtlas : Prop :=
  forall x : ComplexPoint X,
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) => Membership.mem W x /\
      ((forall y : W, Not (Membership.mem (exceptionSet X A U) y.val)) \/
        coordinateChart X p v hp U W A z)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
include maximal in
theorem support_from_coordinates (k : Nat) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)
    (data : coordinateAtlas X p v hp U A z) :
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
  intro x full
  refine Exists.elim (data x) fun W hw => Or.elim hw.2 (fun empty => ?_) (fun chart => ?_)
  next =>
    exact Exists.elim (full W hw.1 Bot.bot (fun h => h)) fun y hy =>
      empty (Subtype.mk y hy.1) hy.2.1
  next =>
    refine Exists.elim chart fun O ho => Exists.elim ho.2 fun s hs =>
      Exists.elim hs.2 fun b hb => Exists.elim hb.2 fun m hm =>
      Exists.elim hm fun R hr => Exists.elim hr fun L act =>
      Exists.elim (coordinate_cut X p v hp U W A z b maximal O ho.1 s hs.1 hb.1 R L act)
        fun K hk => Exists.elim hk.2 fun C hc => ?_
    exact Exists.elim (full W hw.1 (K.sup C) hc.2.1) fun y hy =>
      hy.2.2 (hc.2.2 (Subtype.mk y hy.1) hy.2.1)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5500 in
/-- The same filtered class, old omission and unit force the
failure of this construction on every thin carrier at one step. -/
theorem hodge_coordinate_obstruction (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun w : hodgeClasses Rat Y q =>
    Exists fun s : FilteredSource Y q => Exists fun t : FilteredSource Y q =>
      filteredPair Y q w s t /\
      Exists fun k => k < q /\ Exists fun A => Exists fun z =>
        cleanComponent Y q k w.val A z /\
        Exists fun u : PatchCycles Y q A =>
          rationalPeriod Y q w.val (patchPush Y q A u) = 1 /\
          (Exists fun U => thinCarrier Y q w.val A z U) /\
          forall U, thinCarrier Y q w.val A z U ->
            forall hp : 0 < q, Not (coordinateAtlas Y q w.val hp U A z) := by
  by_contra no
  apply bad
  apply hodge_iff_deeper_drop.mpr
  intro Y i sm pr q b s t hs ht k lt D z clean c read u one
  let w : hodgeClasses Rat Y q :=
    Subtype.mk b (And.intro (Exists.intro s hs) (Exists.intro t ht))
  have unit : rationalPeriod Y q b (patchPush Y q D u) = 1 := (read u).symm.trans one
  by_contra stall
  apply no
  refine Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr ?_)))
  refine Exists.intro q (Exists.intro w (Exists.intro s (Exists.intro t ?_)))
  refine And.intro (And.intro hs ht) (Exists.intro k (And.intro lt ?_))
  refine Exists.intro D (Exists.intro z (And.intro clean (Exists.intro u ?_)))
  refine And.intro unit (And.intro (thin_carrier Y q b D z k lt clean) ?_)
  intro W thin pos data
  refine Exists.elim (support_from_coordinates Y q b pos W D z thin.1 k clean.2.1 u unit data)
    fun C hc => stall (Exists.intro C (And.intro hc.2.1 hc.2.2.2.1))

end
end LegendreTensor.Hodge
