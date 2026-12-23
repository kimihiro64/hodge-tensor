/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import MarkedSupport

/-!
# An odd transfer across a proper algebraic level at a stalled class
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


open scoped Classical

/-- An odd multiple of the marked lift belongs to the integer
span of the other lifts, including the reference. -/
theorem transfer_row {n : Nat} (b : outsideImage X p A) (u : Fin n -> outsideImage X p A)
    (w : Fin n -> Int) (zero : liftSum X p A b u w = 0) (j : Fin n)
    (S : Submodule Int (outsideImage X p A)) (base : Membership.mem S b)
    (rest : forall i, Not (i = j) -> Membership.mem S (u i)) :
    Membership.mem S (HSMul.hSMul (w j) (u j)) := by
  let m (i : Fin n) := HSMul.hSMul (w i) (u i - b)
  have sum : Finset.univ.sum m = 0 := (liftSum_apply X p A b u w).symm.trans zero
  have oth : Membership.mem S ((Finset.univ.erase j).sum m) :=
    S.sum_mem fun i hi => S.smul_mem _ (S.sub_mem (rest i (Finset.mem_erase.mp hi).1) base)
  have eq := Finset.add_sum_erase Finset.univ m (Finset.mem_univ j)
  rw [sum] at eq
  have mem : Membership.mem S (m j) := by
    rw [eq_neg_of_add_eq_zero_left eq]
    exact S.neg_mem oth
  have e : m j + HSMul.hSMul (w j) b = HSMul.hSMul (w j) (u j) := by
    unfold m
    rw [smul_sub, sub_add_cancel]
  rw [<- e]
  exact S.add_mem mem (S.smul_mem _ base)

variable (x : ComplexPoint X) (f : V -> Complex)

/-- On a full germ, each varying regular coordinate takes arbitrarily
many different values at charged points. -/
theorem full_levels (full : fullGerm X A z U x) (hx : Membership.mem V x)
    (closed : closedLevels X V f)
    (varies : forall c : Complex, Exists fun y : V =>
      Membership.mem (cycleComponentSupport X z) y.val /\ Not (f y = c)) (n : Nat) :
    Exists fun q : Fin n -> V =>
      (forall i, Membership.mem (exceptionSet X A U) (q i).val) /\
      Function.Injective (fun i => f (q i)) := by
  let S := Set.image f {y : V | Membership.mem (exceptionSet X A U) y.val}
  let C (c : Complex) := (closed c).choose
  have miss (c : Complex) : Not (Membership.mem (C c : Set X.left) z) := by
    intro h
    have sub : pointClosed X z <= C c :=
      closure_minimal (Set.singleton_subset_iff.mpr h) (C c).isClosed
    exact Exists.elim (varies c) fun y hy => hy.2 (((closed c).choose_spec y).mp (sub hy.1))
  have safe (J : Finset Complex) :
      Not (Membership.mem ((J.sup C : Closeds X.left) : Set X.left) z) := by
    induction J using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact fun h => h
    | @insert c J _ ih =>
      rw [Finset.sup_insert]
      exact fun h => Or.elim h (miss c) ih
  have inf : S.Infinite := by
    intro fin
    refine Exists.elim (full V hx _ (safe fin.toFinset)) fun y hy => ?_
    let b : V := Subtype.mk y hy.1
    have hit : Membership.mem fin.toFinset (f b) :=
      fin.mem_toFinset.mpr (Exists.intro b (And.intro hy.2.1 rfl))
    have incl : C (f b) <= fin.toFinset.sup C := Finset.le_sup hit
    exact hy.2.2 (incl (((closed _).choose_spec b).mpr rfl))
  let e := Set.Infinite.natEmbedding S inf
  have pick (i : Fin n) : Exists fun y : V =>
      Membership.mem (exceptionSet X A U) y.val /\ f y = (e i.val).val := (e i.val).property
  refine Exists.intro (fun i => (pick i).choose)
    (And.intro (fun i => (pick i).choose_spec.1) ?_)
  intro i j h
  exact Fin.val_injective (e.injective (Subtype.ext
    ((pick i).choose_spec.2.symm.trans (h.trans (pick j).choose_spec.2))))

/-- One proper algebraic level contains just the marked center of
the tuple. Every choice of the probe leaves at least unit error.
An odd multiple of the same unit lifts from the other centers. -/
def levelTransfer : Prop :=
  let d := Module.finrank Rat (outsideImage X p A)
  Exists fun y : V => Exists fun t : Fin d -> V =>
    chargedCenter X p U V A a y /\ (forall i, chargedCenter X p U V A a (t i)) /\
    (Exists fun b : outsideImage X p A => Exists fun u : Fin d -> outsideImage X p A =>
      fixedLift X p hp U V A a y b /\ forall i, fixedLift X p hp U V A a (t i) (u i)) /\
    forall b : outsideImage X p A, forall u : Fin d -> outsideImage X p A,
      fixedLift X p hp U V A a y b -> (forall i, fixedLift X p hp U V A a (t i) (u i)) ->
      Not (oneMark X p V A f y t b u) /\
      Exists fun w : Fin d -> Int => Exists fun j : Fin d =>
      Exists fun D : Closeds X.left =>
        Not (Membership.mem (D : Set X.left) z) /\
        (forall h : V, Membership.mem (D : Set X.left) (Point.underlying (X := X) h.val) <->
          f h = f (t j)) /\
        markedAlone X V f y t j /\ rationalPeriod X p v (u j).val = 1 /\
        liftSum X p A b u w = 0 /\ Odd (w j) /\
        (forall S : Submodule Int (outsideImage X p A), Membership.mem S b ->
          (forall i, Not (i = j) -> Membership.mem S (u i)) ->
          Membership.mem S (HSMul.hSMul (w j) (u j))) /\
        forall L, forall k : Int, 1 <= abs (markedError X p V A f y t b u w j L - 2 * k)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5200 in
theorem transfer_at_level (maximal : maximalQuiet X p v A z U)
    (read : readsTransition X p v hp U V a)
    (full : fullGerm X A z U x) (hx : Membership.mem V x)
    (closed : closedLevels X V f)
    (varies : forall c : Complex, Exists fun y : V =>
      Membership.mem (cycleComponentSupport X z) y.val /\ Not (f y = c)) :
    levelTransfer X p v hp U V A z a f := by
  let d := Module.finrank Rat (outsideImage X p A)
  refine Exists.elim (full_levels X U V A z x f full hx closed varies (d+1)) fun q hq => ?_
  let y := q 0
  let t := fun i : Fin d => q i.succ
  have hit (i : Fin (d+1)) :=
    charge_at_exception X p v hp U V A z a maximal read (q i) (hq.1 i)
  have alone (j : Fin d) : markedAlone X V f y t j :=
    And.intro (fun e => Fin.succ_ne_zero j (hq.2 e).symm)
      (fun i h e => h (Fin.succ_injective d (hq.2 e)))
  refine Exists.intro y (Exists.intro t (And.intro (hit 0)
    (And.intro (fun i => hit i.succ) (And.intro ?_ ?_))))
  next =>
    have pick := fixed_lift_exists X p v hp U V A z a maximal read
    exact Exists.elim (pick y (hit 0)) fun b hb =>
      Exists.intro b (Exists.intro (fun i => (pick (t i) (hit i.succ)).choose)
        (And.intro hb (fun i => (pick (t i) (hit i.succ)).choose_spec)))
  next =>
    intro b u ref rows
    refine And.intro ?_ ?_
    next =>
      intro good
      refine Exists.elim (repeated_mark X p V A f y t b u good) fun j hj =>
        Or.elim hj (alone j).1 (fun e => ?_)
      exact Exists.elim e fun i hi => (alone j).2 i hi.1 hi.2
    next =>
      have one := fixedLift.period X p v hp U V A a read _ _ ref
      have width : Module.finrank Rat (liftKernel X p v A) < d := by
        refine Exists.elim b.property fun c hc => ?_
        have eq : patchPush X p A c = b.val := hc
        exact (lift_width X p v A c ((congrArg (rationalPeriod X p v) eq).trans one)).le
      refine Exists.elim (odd_lift_relation X p v hp U V A a y t b u read ref rows width)
        fun w hw => Exists.elim hw.2 fun j hj => Exists.elim (closed (f (t j))) fun D hd =>
        Exists.intro w (Exists.intro j (Exists.intro D (And.intro ?_ (And.intro hd
          (And.intro (alone j) (And.intro (fixedLift.period X p v hp U V A a read _ _ (rows j))
          (And.intro hw.1 (And.intro hj (And.intro (transfer_row X p A b u w hw.1 j)
            (isolated_floor X p V A f y t b u w j hw.1 hj (alone j)))))))))))
      intro h
      have sub : pointClosed X z <= D :=
        closure_minimal (Set.singleton_subset_iff.mpr h) D.isClosed
      exact (alone j).1 ((hd y).mp (sub (exception_inside X p v A z U maximal _ (hq.1 0))))

/-- There is a proper level transfer in arbitrarily small analytic
patches. The varying coordinate exists and may also be prescribed. -/
def recurrentTransfer : Prop :=
  Exists fun O : X.left.Opens => IsAffineOpen O /\
  forall N : Opens (TopCat.of (ComplexPoint X)), Membership.mem N x ->
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem W x /\ W <= N /\
      (forall y : W, Membership.mem (Point.overOpen (X := X) O) y.val) /\
      Exists fun c => readsTransition X p v hp U W c /\
        let varies := fun g : LocalSection X O => forall zeta : Complex,
          Exists fun y : W => Membership.mem (cycleComponentSupport X z) y.val /\
            Not (Point.evaluate O g y.val = zeta)
        (Exists fun g => varies g) /\
        forall g, varies g -> levelTransfer X p v hp U W A z c (fun y => Point.evaluate O g y.val)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5500 in
theorem recurrence_of_full (maximal : maximalQuiet X p v A z U)
    (full : fullGerm X A z U x) (below : Order.coheight z < dim X.left)
    (prices : carrierPrices X A z U x) :
    recurrentTransfer X p v hp U A z x := by
  refine Exists.elim prices.2 fun O ho => Exists.elim ho.2 fun V hv =>
    Exists.intro O (And.intro ho.1 ?_)
  intro N hn
  refine Exists.elim (exists_contractibleOpen_le X x (Min.min N V) (And.intro hn hv.2.1))
    fun W hw => ?_
  have ct : ContractibleSpace W := hw.2.1
  have inside (y : W) : Membership.mem (Point.overOpen (X := X) O) y.val :=
    hv.1 (Subtype.mk y.val (hw.2.2 y.property).2)
  refine Exists.elim (transition_class X p v hp U W maximal.2.2.1) fun c hc =>
    Exists.intro W (And.intro hw.1 (And.intro (hw.2.2.trans inf_le_left)
      (And.intro inside (Exists.intro c (And.intro hc (And.intro ?_ ?_))))))
  next =>
    refine Exists.elim (anchor_products X O W inside A z U x full hw.1 below ho.1 2)
      fun s hs => Exists.elim hs.2 fun t ht => Exists.intro (s 0) ?_
    intro zeta
    have first : Point.evaluate O (s 0) (t 0).val = 1 := (ht.2 0 0).trans (ite_eq_left rfl)
    have second : Point.evaluate O (s 0) (t 1).val = 0 :=
      (ht.2 1 0).trans (ite_eq_right (by decide))
    by_cases e : zeta = 1
    next =>
      exact Exists.intro (t 1) (And.intro (exception_inside X p v A z U maximal _ (ht.1 1))
        (fun h => zero_ne_one (second.symm.trans (h.trans e))))
    next =>
      exact Exists.intro (t 0) (And.intro (exception_inside X p v A z U maximal _ (ht.1 0))
        (fun h => e (h.symm.trans first)))
  next =>
    intro g diff
    exact transfer_at_level X p v hp U W A z c x _ maximal hc full hw.1
      (section_levels X O W inside g) diff

def forcedTransfer (h : hodgeClasses Rat X p) (k : Nat) : Prop :=
  cleanComponent X p k h.val A z /\
    (Exists fun W => thinCarrier X p h.val A z W) /\
    forall W, thinCarrier X p h.val A z W ->
      Not (markAtlas X p h.val hp W A z) /\
      Exists fun t => fullGerm X A z W t /\ recurrentTransfer X p h.val hp W A z t

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5500 in
theorem transfers_of_failed_class (v : hodgeClasses Rat X p) (below : p < dim X.left)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val)) :
    Exists fun r => r < p /\ Exists fun D => Exists fun y =>
      forcedTransfer X p hp D y v r := by
  refine Exists.elim (stalled_stratum X p hp v bad) fun r hr =>
    Exists.elim hr.2 fun D hd => Exists.elim hd.2 fun y hy =>
    Exists.elim hy.2 fun a ha => Exists.elim (LinearMap.mem_range.mp ha.1) fun u hu => ?_
  have stable : stableBelow X p r D := by
    by_contra no
    exact hd.1 ((drop_iff_unstable X p r D).mpr no)
  have one : rationalPeriod X p v.val (patchPush X p D u) = 1 :=
    (congrArg (rationalPeriod X p v.val) hu).trans ha.2.1
  refine Exists.intro r (And.intro hr.1 (Exists.intro D (Exists.intro y
    (And.intro hy.1 (And.intro (thin_carrier X p v.val D y r hr.1 hy.1) ?_)))))
  intro W thin
  refine And.intro ?_ ?_
  next =>
    intro data
    refine Exists.elim (support_from_mark X p v.val hp W D y thin.1 r
      hy.1.2.1 u one data) fun C hc =>
      hd.1 (Exists.intro C (And.intro hc.2.1 hc.2.2.2.1))
  next =>
    refine Exists.elim (obstruction_at_point X p v r D y W hr.1 below hy.1 stable u one thin.1)
      fun t ht => Exists.intro t (And.intro ht.1 ?_)
    have smaller : Order.coheight y < dim X.left := by
      rw [hy.1.2.1]
      exact ENat.natCast_lt_natCast.mpr (hr.1.trans below)
    exact recurrence_of_full X p v.val hp W D y t thin.1 ht.1 smaller ht.2.1

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5500 in
/-- A counterexample forces the same stratum to defeat the single
comparison and to carry odd transfers on every thin carrier. -/
theorem hodge_odd_transfer (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun s : FilteredSource Y q => Exists fun t : FilteredSource Y q =>
      filteredPair Y q w s t /\
        Exists fun r => r < q /\ Exists fun D => Exists fun y =>
          forcedTransfer Y q pos D y w r := by
  by_contra no
  apply bad
  apply hodge_iff_interior.mpr
  intro Y i sm pr q pos below e b unit
  apply (patchSaving_iff Y q b).mpr
  intro lift
  let w : hodgeClasses Rat Y q := Subtype.mk (reducedBetti Y q pos e)
    ((reduced_image Y q pos _).mp (Exists.intro e rfl))
  have fail : Not (Membership.mem (algebraicCycleClassSpan Y q) w.val) := by
    intro alg
    exact one_ne_zero (unit.symm.trans ((algebraic_iff_lift_tests Y q w.val).mp alg b lift))
  refine Exists.elim w.property.1 fun s hs => Exists.elim w.property.2 fun t ht => ?_
  apply no
  exact Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro below (Exists.intro w
      (Exists.intro s (Exists.intro t (And.intro (And.intro hs ht)
        (transfers_of_failed_class Y q pos w below fail)))))))))))

end
end LegendreTensor.Hodge
