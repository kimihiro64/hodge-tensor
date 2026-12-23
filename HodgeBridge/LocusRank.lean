/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LocusSupport

/-!
# One of the transition loci already pays the full local price
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (v : hodgeClasses Rat X p)
    (s t : FilteredSource X p) (U : Opens (TopCat.of (ComplexPoint X)))
    (A : Closeds X.left) (z : X.left) (x : ComplexPoint X)

def locusFull (S : Set (ComplexPoint X)) : Prop :=
  forall N : Opens (TopCat.of (ComplexPoint X)), Membership.mem N x ->
    forall D : Closeds X.left, Not (Membership.mem (D : Set X.left) z) ->
      Exists fun y : ComplexPoint X => Membership.mem N y /\
        Membership.mem S y /\
        Not (Membership.mem (D : Set X.left) (Point.underlying (X := X) y))

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem full_union (S T : Set (ComplexPoint X)) (full : locusFull X z x (Max.max S T)) :
    locusFull X z x S \/ locusFull X z x T := by
  unfold locusFull
  by_contra! no
  have a := no.1
  have b := no.2
  refine Exists.elim a fun V hv => Exists.elim hv.2 fun C hc =>
    Exists.elim b fun W hw => Exists.elim hw.2 fun D hd => ?_
  have miss : Not (Membership.mem ((Max.max C D : Closeds X.left) : Set X.left) z) :=
    fun m => Or.elim m hc.1 hd.1
  refine Exists.elim (full (Min.min V W) (And.intro hv.1 hw.1) _ miss) fun y hy =>
    hy.2.2 (Or.elim hy.2.1 (fun ys => Or.inl (hc.2 y hy.1.1 ys))
      (fun yt => Or.inr (hd.2 y hy.1.2 yt)))

variable (S : Set (ComplexPoint X))

def locusRows (V N : Opens (TopCat.of (ComplexPoint X))) : Set V :=
  {y | Membership.mem S y.val /\ Membership.mem N y.val}

/-- Same point, same locus and all regular measurements,
including those chosen after the neighborhood. -/
def fullPrice : Prop :=
  locusClosure X S = pointClosed X z /\
  forall (O : X.left.Opens) (V : Opens (TopCat.of (ComplexPoint X))),
    (forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val) ->
    Membership.mem V x ->
    forall N : Opens (TopCat.of (ComplexPoint X)), Membership.mem N x ->
    forall (n : Nat) (f : Fin n -> LocalSection X O),
      let R := Module.finrank Complex (rowSpan X O V f (stratumRows X z V))
      rowCode X O V f (locusRows X S V N) R /\
        forall m, rowCode X O V f (locusRows X S V N) m -> R <= m

set_option maxHeartbeats 1700000 in
theorem price_of_full (sub : locusClosure X S <= pointClosed X z)
    (full : locusFull X z x S) : fullPrice X z x S := by
  have contains := (locusClosure_le X S _).mp (le_refl (locusClosure X S))
  constructor
  next =>
    refine le_antisymm sub (closure_minimal (Set.singleton_subset_iff.mpr ?_)
      (locusClosure X S).isClosed)
    by_contra no
    refine Exists.elim (full Top.top trivial _ no) fun y hy => hy.2.2 (contains y hy.2.1)
  intro O V inside hx N hn n f
  let B := locusRows X S V N
  let T := stratumRows X z V
  have incl : B <= T := fun y hy => sub (contains y.val hy.1)
  have le : rowSpan X O V f B <= rowSpan X O V f T :=
    Submodule.span_mono (Set.image_mono incl)
  have eq : rowSpan X O V f B = rowSpan X O V f T := by
    refine Submodule.eq_of_le_of_finrank_le le (le_of_not_gt ?_)
    intro less
    refine Exists.elim (row_equation X O V inside f B T incl less) fun g hg =>
      Exists.elim (section_levels X O V inside g 0) fun C hc => ?_
    have avoid : Not (Membership.mem (C : Set X.left) z) := by
      intro h
      have all : pointClosed X z <= C := closure_minimal (Set.singleton_subset_iff.mpr h) C.isClosed
      exact Exists.elim hg.2 fun a ha => ha.2 ((hc a).mp (all ha.1))
    refine Exists.elim (full (Min.min V N) (And.intro hx hn) C avoid) fun y hy => ?_
    let a : V := Subtype.mk y hy.1.1
    exact hy.2.2 ((hc a).mpr (hg.1 a (And.intro hy.2.1 hy.1.2)))
  have hit := row_attained X O V f B
  rw [eq] at hit
  refine And.intro hit ?_
  intro m code
  have bound := row_price X O V f B m code
  rw [eq] at bound
  exact bound

def locusStratum (k : Nat) : Prop :=
  germStratum X p hp v s t A z k /\
  forall W, thinCarrier X p v.val A z W ->
    let D := transitionSupport X p s W A
    (forall C, D <= C <-> outside X (Max.max A C) <= W) /\
    vanishesOff X p v.val (Max.max A D) /\
    Module.finrank Rat (outsideImage X p (Max.max A D)) <
      Module.finrank Rat (outsideImage X p A) /\
    D = pointClosed X z /\
    Exists fun y => fullGerm X A z W y /\
      (Exists fun b => recurringBands X p v s t W A z y b) /\
      (fullPrice X z y (lowerFailure X p s W A) \/
        fullPrice X z y (residueLocus X p W A))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5300 in
theorem price_at_failure (pair : filteredPair X p v s t) (k : Nat)
    (stall : germStratum X p hp v s t A z k) :
    locusStratum X p hp v s t A z k := by
  refine And.intro stall ?_
  intro W thin
  let D := transitionSupport X p s W A
  have hz := stall.1.1.1.2.1.2.1
  refine Exists.elim (stall.1.2 W thin).2 fun y hy =>
    Exists.elim hy.2 fun b hb => Exists.elim (LinearMap.mem_range.mp hb.1.1) fun u hu => ?_
  have one : rationalPeriod X p v.val (patchPush X p A u) = 1 :=
    (congrArg (rationalPeriod X p v.val) hu).trans hb.1.2.1
  have drop := transition_drop X p hp v s t W A z pair thin.1 k hz u one
  have mem : Membership.mem (D : Set X.left) z := by
    by_contra no
    exact (drop_iff_unstable X p k A).mp
      (Exists.intro D (And.intro (drop.2.2.2 no).1 drop.2.2.1)) stall.1.1.1.1
  have eq : D = pointClosed X z := le_antisymm drop.1
    (closure_minimal (Set.singleton_subset_iff.mpr mem) D.isClosed)
  refine And.intro (transitionSupport_le X p hp v s t W A z pair thin.1)
    (And.intro drop.2.1 (And.intro drop.2.2.1 (And.intro eq (Exists.intro y
      (And.intro hy.1 (And.intro (Exists.intro b hb.1) ?_))))))
  have full : locusFull X z y (exceptionSet X A W) := hy.1
  rw [transition_loci X p hp s W A v t z pair thin.1] at full
  exact Or.imp (price_of_full X z y (lowerFailure X p s W A) (le_trans le_sup_left drop.1))
    (price_of_full X z y (residueLocus X p W A) (le_trans le_sup_right drop.1))
    (full_union X z y _ _ full)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
theorem hodge_locus_obstruction (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun a : FilteredSource Y q => Exists fun b : FilteredSource Y q =>
      filteredPair Y q w a b /\
        Exists fun k => k < q /\ Exists fun D => Exists fun y =>
          locusStratum Y q pos w a b D y k := by
  refine Exists.elim (hodge_side_boundary_obstruction bad) fun Y hY =>
    Exists.elim hY fun i hi => Exists.elim hi fun sm hs => Exists.elim hs fun pr hr =>
    Exists.elim hr fun q hq => Exists.elim hq fun pos h =>
    Exists.elim h.2 fun w hw => Exists.elim hw fun a ha =>
    Exists.elim ha fun b hb => Exists.elim hb.2 fun k hk =>
    Exists.elim hk.2 fun D hD => Exists.elim hD fun y hy => ?_
  exact Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro h.1 (Exists.intro w
      (Exists.intro a (Exists.intro b (And.intro hb.1 (Exists.intro k (And.intro hk.1
        (Exists.intro D (Exists.intro y
          (price_at_failure Y q pos w a b D y hb.1 k hy)))))))))))))))

end
end LegendreTensor.Hodge
