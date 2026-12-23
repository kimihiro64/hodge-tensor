/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ActionCosts

/-!
# One local algebraic level and one exact transition coordinate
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

variable (maximal : maximalQuiet X p v A z U)
    (x : V) {m r n : Nat} (s : Fin m -> lowSample X p V)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4800 in
include maximal in
/-- The cut on the smaller chart uses a single algebraic level.
The same chart has an exact action on the original period itself. -/
theorem germ_cut (O : X.left.Opens)
    (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)
    (g : LocalSection X O)
    (varies : forall c : Complex, Exists fun y : V =>
      Membership.mem (cycleComponentSupport X z) y.val /\ Not (Point.evaluate O g y.val = c))
    (read : readsTransition X p v hp U V a)
    (gen : germGenerators X p V x s r)
    (fit : fitsCharges X p U V A a s (fun y => Point.evaluate O g y.val) r n) :
    Exists fun D : Closeds X.left =>
      Not (Membership.mem (D : Set X.left) z) /\
      (forall y : V, Membership.mem (D : Set X.left) (Point.underlying (X := X) y.val) <->
        Point.evaluate O g y.val = Point.evaluate O g x.val) /\
      Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
        Membership.mem W x.val /\ W <= V /\
        (forall y : W, Membership.mem (exceptionSet X A U) y.val ->
          Membership.mem (D : Set X.left) (Point.underlying (X := X) y.val)) /\
        Exists fun b => readsTransition X p v hp U W b /\
          actsOnLinks X p U W A b (transitionLine X p U W b)
            (lineMultiplier (Point.evaluate O g x.val)) (fun y => Point.evaluate O g y.val) := by
  let levels := section_levels X O V inside g
  refine Exists.elim (levels (Point.evaluate O g x.val)) fun D hd =>
    Exists.intro D (And.intro ?_ (And.intro hd ?_))
  next =>
    intro h
    have sub : pointClosed X z <= D :=
      closure_minimal (Set.singleton_subset_iff.mpr h) D.isClosed
    exact Exists.elim (varies _) fun y hy => hy.2 ((hd y).mp (sub hy.1))
  next =>
    refine Exists.elim (sole_level X p v hp U V A z a x s _ maximal read gen fit levels)
      fun P hP => Exists.elim (exists_contractibleOpen_le X x.val P hP.1) fun W hw => ?_
    have ct : ContractibleSpace W := hw.2.1
    have le : W <= V := hw.2.2.trans hP.2.1
    have fixed (y : W) (mem : Membership.mem (exceptionSet X A U) y.val) :
        Point.evaluate O g y.val = Point.evaluate O g x.val :=
      hP.2.2 (Subtype.mk y.val (le y.property)) (hw.2.2 y.property) mem
    refine Exists.intro W (And.intro hw.1 (And.intro le (And.intro ?_ ?_)))
    next =>
      intro y mem
      exact (hd (Subtype.mk y.val (le y.property))).mpr (fixed y mem)
    next =>
      exact Exists.elim (transition_class X p v hp U W maximal.2.2.1) fun b hb =>
        Exists.intro b (And.intro hb (line_action X p U W A b _ _ fixed))

/-- The analytic data are selected before a smaller patch is known.
No a priori operator, poles or algebraic covering sets are supplied. -/
def germChart : Prop :=
  Exists fun O : X.left.Opens =>
    (forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val) /\
    Exists fun g : LocalSection X O =>
      let f := fun y : V => Point.evaluate O g y.val
      (forall c : Complex, Exists fun y : V =>
        Membership.mem (cycleComponentSupport X z) y.val /\ Not (f y = c)) /\
      Exists fun b => readsTransition X p v hp U V b /\
      Exists fun m : Nat => Exists fun s : Fin m -> lowSample X p V =>
      Exists fun r : Nat => germGenerators X p V x s r /\
      Exists fun n : Nat => fitsCharges X p U V A b s f r n

def germAtlas : Prop :=
  forall y : ComplexPoint X,
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      Exists fun hy : Membership.mem W y =>
        (forall t : W, Not (Membership.mem (exceptionSet X A U) t.val)) \/
          germChart X p v hp U W A z (Subtype.mk y hy)

set_option maxHeartbeats 1900000 in
include maximal in
theorem no_germ_chart (full : fullGerm X A z U x.val) :
    Not (germChart X p v hp U V A z x) := by
  intro data
  refine Exists.elim data fun O ho => Exists.elim ho.2 fun g hg =>
    Exists.elim hg.2 fun b hb => Exists.elim hb.2 fun m hm =>
    Exists.elim hm fun s hs => Exists.elim hs fun r hr =>
    Exists.elim hr.2 fun n fit =>
    Exists.elim (germ_cut X p v hp U V A z b maximal x s O ho.1 g hg.1 hb.1 hr.1 fit)
      fun D hd => Exists.elim hd.2.2 fun W hw => ?_
  exact Exists.elim (full W hw.1 D hd.1) fun y hy =>
    hy.2.2 (hw.2.2.1 (Subtype.mk y hy.1) hy.2.1)

set_option maxHeartbeats 1900000 in
include maximal in
theorem support_from_germs (k : Nat) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)
    (data : germAtlas X p v hp U A z) :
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
  refine Exists.elim (data x) fun W hw => Exists.elim hw fun hx h => ?_
  exact Or.elim h
    (fun empty => Exists.elim (full W hx Bot.bot (fun e => e)) fun y hy =>
      empty (Subtype.mk y hy.1) hy.2.1)
    (no_germ_chart X p v hp U W A z maximal (Subtype.mk x hx) full)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5500 in
/-- The same filtered class, old omission and unit force the
failure of this construction on every thin carrier at one step. -/
theorem hodge_germ_obstruction (bad : Not HodgeConjecture) :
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
            forall hp : 0 < q, Not (germAtlas Y q w.val hp U A z) := by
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
  refine Exists.elim (support_from_germs Y q b pos W D z thin.1 k clean.2.1 u unit data)
    fun C hc => stall (Exists.intro C (And.intro hc.2.1 hc.2.2.2.1))

end
end LegendreTensor.Hodge
