/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LocalTransfer

/-!
# Unbounded relative boundary rank after every proper algebraic deletion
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

variable (x : ComplexPoint X) (D : Closeds X.left)

theorem full_after_cut (full : fullGerm X A z U x)
    (miss : Not (Membership.mem (D : Set X.left) z)) :
    fullGerm X (Max.max A D) z U x := by
  intro N hx E he
  refine Exists.elim (full N hx (Max.max D E) (fun h => Or.elim h miss he))
    fun y hy => Exists.intro y (And.intro hy.1 (And.intro
      (And.intro (And.intro trivial ?_) hy.2.1.2) (fun e => hy.2.2 (Or.inr e))))
  intro h
  exact Or.elim h hy.2.1.1.2 (fun e => hy.2.2 (Or.inl e))

/-- For any prescribed deletion and scale, choose the new pieces
away from that deletion. The marked algebraic level misses all the
other new pieces. Both sides retain the entire old quiet open. -/
def largeBoundary (N : Opens (TopCat.of (ComplexPoint X))) (m : Nat) : Prop :=
  let n := Module.finrank Rat (outsideImage X p A) + m
  Exists fun P : Fin (n+1) -> Opens (TopCat.of (ComplexPoint X)) =>
    (forall i, P i <= Min.min N (outside X (Max.max A D))) /\
    (forall i j, Not (j = i) -> forall t, Membership.mem (P i) t ->
      Not (Membership.mem (P j) t)) /\
    (forall i, Exists fun t => Membership.mem (P i) t /\
      Membership.mem (exceptionSet X A U) t) /\
    boundaryRoom X p U (allWindows X U P) le_sup_right (m+1) /\
    Exists fun j : Fin (n+1) => Exists fun C : Closeds X.left =>
      Not (Membership.mem (C : Set X.left) z) /\
      (Exists fun t => Membership.mem (P j) t /\ Membership.mem (exceptionSet X A U) t /\
        Membership.mem (C : Set X.left) (Point.underlying (X := X) t)) /\
      (forall i, Not (i = j) -> P i <= outside X C) /\
      detectedPair X p v (Max.max (P j) U) (otherWindows X U P j)

variable (maximal : maximalQuiet X p v A z U)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6100 in
include maximal in
private theorem from_interpolation [ContractibleSpace V]
    (read : readsTransition X p v hp U V a)
    (N : Opens (TopCat.of (ComplexPoint X))) (sub : V <= N) (m : Nat)
    (O : X.left.Opens) (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)
    (s : Fin (Module.finrank Rat (outsideImage X p A) + m + 1) -> LocalSection X O)
    (table : anchorTable X O V (Max.max A D) U x _ s) :
    largeBoundary X p v U A z D N m := by
  classical
  let d := Module.finrank Rat (outsideImage X p A)
  let n := d + m
  refine Exists.elim table.2 fun t ht => ?_
  have mem (i : Fin (n+1)) : Membership.mem (exceptionSet X A U) (t i).val :=
    And.intro (outside_le X le_sup_left (ht.1 i).1) (ht.1 i).2
  have inj : Function.Injective t := by
    intro i j e
    have h := ht.2 i i
    rw [e, ht.2, ite_eq_left rfl] at h
    by_contra ne
    rw [ite_eq_right ne] at h
    exact zero_ne_one h
  have pick (i : Fin (n+1)) := fixed_lift_exists X p v hp U V A z a maximal read (t i)
    (charge_at_exception X p v hp U V A z a maximal read _ (mem i))
  let b := fun i => (pick i).choose
  have lift (i : Fin (n+1)) := (pick i).choose_spec
  have width : Module.finrank Rat (liftKernel X p v A) < n := by
    have one := fixedLift.period X p v hp U V A a read _ _ (lift 0)
    refine Exists.elim (b 0).property fun c hc => ?_
    have eq : patchPush X p A c = (b 0).val := hc
    exact Nat.lt_of_lt_of_le (show Module.finrank Rat (liftKernel X p v A) < d from
      (lift_width X p v A c ((congrArg (rationalPeriod X p v) eq).trans one)).le)
      (Nat.le_add_right d m)
  refine Exists.elim (odd_lift_relation X p v hp U V A a (t 0)
    (fun i : Fin n => t i.succ) (b 0) (fun i => b i.succ) read (lift 0)
      (fun i => lift i.succ) width) fun w hw => Exists.elim hw.2 fun j hj =>
    Exists.elim (section_levels X O V inside (s j.succ) 1) fun C hc => ?_
  have on (i : Fin (n+1)) :
      Membership.mem (C : Set X.left) (Point.underlying (X := X) (t i).val) <->
        i = j.succ := by
    rw [hc]
    change Point.evaluate O (s j.succ) (t i).val = 1 <-> i = j.succ
    rw [ht.2]
    by_cases e : i = j.succ
    next => subst i; simp
    next => simp [e, Ne.symm e]
  have miss : Not (Membership.mem (C : Set X.left) z) := by
    intro h
    have cover : pointClosed X z <= C := closure_minimal (Set.singleton_subset_iff.mpr h) C.isClosed
    exact Fin.succ_ne_zero j ((on 0).mp (cover (exception_inside X p v A z U maximal _ (mem 0)))).symm
  refine Exists.elim (disjoint_windows X V (Max.max A D) t inj (fun i => (ht.1 i).1))
    fun Q hq => ?_
  let P := fun i => if i = j.succ then Q i else Min.min (Q i) (outside X C)
  have le (i) : P i <= Q i := by
    unfold P
    split
    next => exact le_rfl
    next => exact inf_le_left
  have hit (i) : Membership.mem (P i) (t i).val := by
    unfold P
    split
    next => exact hq.1 i
    next h => exact And.intro (hq.1 i) (And.intro trivial (fun e => h ((on i).mp e)))
  have sep (i k) (ne : Not (k = i)) (y) (hi : Membership.mem (P i) y)
      (hk : Membership.mem (P k) y) := hq.2.2 i k ne y (le i hi) (le k hk)
  have safe (i) : P i <= Min.min V (outside X A) :=
    ((le i).trans (hq.2.1 i)).trans (inf_le_inf le_rfl (outside_le X le_sup_left))
  have rank := windows_rank X p v hp U V A a read maximal.2.2.1 maximal.2.1 t b lift P hit safe sep
  have count : n + 1 - Module.finrank Rat (outsideImage X p A) = m+1 := by unfold n d; omega
  rw [count] at rank
  refine Exists.intro P (And.intro (fun i => ((le i).trans (hq.2.1 i)).trans
    (inf_le_inf sub le_rfl)) (And.intro sep (And.intro
    (fun i => Exists.intro _ (And.intro (hit i) (mem i))) (And.intro rank ?_))))
  refine Exists.intro j.succ (Exists.intro C (And.intro miss (And.intro
    (Exists.intro _ (And.intro (hit j.succ) (And.intro (mem j.succ) ((on _).mpr rfl))))
    (And.intro ?_ (odd_window_pair X p v hp U V A a read maximal.2.2.1
      t b lift w j hw.1 hj P hit sep)))))
  intro i ne
  unfold P
  rw [ite_eq_right ne]
  exact inf_le_right

/-- Measure the relative boundary image after deleting a proper
algebraic set from the new pieces only. A different finite bound is
allowed at every point. -/
def localBoundaryBound : Prop :=
  forall y : ComplexPoint X, Exists fun N : Opens (TopCat.of (ComplexPoint X)) =>
    Membership.mem N y /\ Exists fun E : Closeds X.left =>
      Not (Membership.mem (E : Set X.left) z) /\
      Exists fun r : Nat => forall J : Opens (TopCat.of (ComplexPoint X)),
        J <= Min.min N (outside X (Max.max A E)) ->
        Not (boundaryRoom X p U (Max.max J U) le_sup_right (r+1))

def boundaryGrowth : Prop :=
  forall N : Opens (TopCat.of (ComplexPoint X)), Membership.mem N x ->
    forall E : Closeds X.left, Not (Membership.mem (E : Set X.left) z) ->
      forall r, largeBoundary X p v U A z E N r

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5300 in
include maximal hp in
/-- Arbitrary rank survives in one finite family at each requested
scale, even if the new pieces must avoid a prescribed algebraic set. -/
theorem growth_at_full (full : fullGerm X A z U x)
    (below : Order.coheight z < dim X.left) :
    boundaryGrowth X p v U A z x := by
  have bas := X.left.isBasis_affineOpens
  unfold Opens.IsBasis at bas
  refine Exists.elim (bas.exists_subset_of_mem_open
    (Set.mem_univ (Point.underlying (X := X) x)) isOpen_univ) fun S hs =>
    Exists.elim hs.1 fun O ho => ?_
  let V : Opens (TopCat.of (ComplexPoint X)) :=
    Opens.mk (Point.overOpen (X := X) O) (Point.isOpen_overOpen O)
  have hx : Membership.mem V x := by
    change Membership.mem (O : Set X.left) (Point.underlying (X := X) x)
    rw [ho.2]
    exact hs.2.1
  intro N hn E miss m
  refine Exists.elim (exists_contractibleOpen_le X x (Min.min N V) (And.intro hn hx))
    fun W hw => ?_
  have ct : ContractibleSpace W := hw.2.1
  have inside (y : W) : Membership.mem (Point.overOpen (X := X) O) y.val :=
    (hw.2.2 y.property).2
  have full' := full_after_cut X U A z x E full miss
  let d := Module.finrank Rat (outsideImage X p A)
  refine Exists.elim (anchor_products X O W inside (Max.max A E) z U x full' hw.1
    below ho.1 (d+m+1)) fun s table =>
    Exists.elim (transition_class X p v hp U W maximal.2.2.1) fun c hc => ?_
  exact from_interpolation X p v hp U W A z c x E maximal hc N (hw.2.2.trans inf_le_left)
    m O inside s table

set_option maxHeartbeats 1600000 in
include maximal hp in
theorem support_from_boundary (below : Order.coheight z < dim X.left)
    (k : Nat) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)
    (bound : localBoundaryBound X p U A z) :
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
  refine Exists.elim (bound y) fun N hn => Exists.elim hn.2 fun E he =>
    Exists.elim he.2 fun r cap =>
    Exists.elim (growth_at_full X p v hp U A z y maximal full below N hn.1 E he.1 r)
      fun P hP => ?_
  exact cap (iSup P) (iSup_le hP.1) hP.2.2.2.1

def forcedBoundary (h : hodgeClasses Rat X p) (k : Nat) : Prop :=
  cleanComponent X p k h.val A z /\
    (Exists fun W => thinCarrier X p h.val A z W) /\
    forall W, thinCarrier X p h.val A z W ->
      Not (localBoundaryBound X p W A z) /\
      Exists fun t => fullGerm X A z W t /\ boundaryGrowth X p h.val W A z t

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5500 in
include hp in
theorem boundaries_of_failed_class (v : hodgeClasses Rat X p) (below : p < dim X.left)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val)) :
    Exists fun r => r < p /\ Exists fun D => Exists fun y =>
      forcedBoundary X p D y v r := by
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
  have smaller : Order.coheight y < dim X.left := by
    rw [hy.1.2.1]
    exact ENat.natCast_lt_natCast.mpr (hr.1.trans below)
  intro W thin
  refine And.intro ?_ ?_
  next =>
    intro data
    refine Exists.elim (support_from_boundary X p v.val hp W D y thin.1 smaller r
      hy.1.2.1 u one data) fun C hc =>
      hd.1 (Exists.intro C (And.intro hc.2.1 hc.2.2.2.1))
  next =>
    refine Exists.elim (obstruction_at_point X p v r D y W hr.1 below hy.1 stable u one thin.1)
      fun t ht => Exists.intro t (And.intro ht.1 ?_)
    exact growth_at_full X p v.val hp W D y t thin.1 ht.1 smaller

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5500 in
/-- Failure forces unbounded relative boundary rank at a point of
every thin carrier of one stratum of the same filtered class. -/
theorem hodge_boundary_growth (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun _ : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun s : FilteredSource Y q => Exists fun t : FilteredSource Y q =>
      filteredPair Y q w s t /\
        Exists fun r => r < q /\ Exists fun D => Exists fun y =>
          forcedBoundary Y q D y w r := by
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
        (boundaries_of_failed_class Y q pos w below fail)))))))))))

end
end LegendreTensor.Hodge
