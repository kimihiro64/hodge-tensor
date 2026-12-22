/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import JointObstruction

/-!
# Uniform recovery from arbitrary collections of punctured section maps
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : hodgeClasses Rat X p) (k : Nat) (A : Closeds X.left) (z : X.left)

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))
    (x : ComplexPoint X)

variable (b : PeriodDomain X p) (a : linkClass X p (Min.min V U))

/-- At the data of the zero boundary, any requested output
precision can be forced by agreement on finitely many readings.
Only data of actual cycles are compared. -/
def finiteControl {I : Type} {M : I -> Type}
    (F : forall i, OpenGroup (2*p-1) (Min.min V U) -> M i)
    (decode : (forall i, M i) -> Complex) : Prop :=
  forall e : Real, 0 < e -> Exists fun s : Finset I =>
    forall w : OpenGroup (2*p-1) (Min.min V U),
      (forall i, Membership.mem s i -> F i w = F i 0) ->
      Norm.norm (decode (fun i => F i w) - decode (fun i => F i 0)) < e

/-- No decoder with finite control at zero attains uniform error
strictly less than one. This includes arbitrary index sets. -/
def recoveryFloor {I : Type} {M : I -> Type}
    (F : forall i, OpenGroup (2*p-1) (Min.min V U) -> M i) : Prop :=
  forall decode : (forall i, M i) -> Complex, finiteControl X p U V F decode ->
    forall r : Real, r < 1 ->
      let T := linkDual X p (Min.min V U) a
      Exists fun w : OpenGroup (2*p-1) (Min.min V U) =>
        linkLift X p hp U V b w /\ T w = 1 /\ T (-w) = -1 /\
        (r < Norm.norm (decode (fun i => F i w) - (T w : Complex)) \/
          r < Norm.norm (decode (fun i => F i (-w)) - (T (-w) : Complex))) /\
        Norm.norm ((0 : Complex) - (T w : Complex)) = 1 /\
        Norm.norm ((0 : Complex) - (T (-w) : Complex)) = 1

variable (tests : linkTests X p v z hp U x b)
    (hx : Membership.mem V x) (read : readsTransition X p v.val hp U V a)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
include tests hx read in
theorem recovery_floor {I : Type} {M : I -> Type}
    (F : forall i, OpenGroup (2*p-1) (Min.min V U) -> M i)
    (blind : forall i, blindAfter X p z U V x (F i)) :
    recoveryFloor X p hp U V b a F := by
  classical
  intro decode control r hr
  refine Exists.elim (control (1-r) (sub_pos.mpr hr)) fun s hs => ?_
  let G := fun i : s => F i.val
  have localTest := ((tests.2 V hx).2 a read).2 s (fun i => M i.val) G
    (fun i => blind i.val)
  refine Exists.elim localTest fun w hw => ?_
  let T := linkDual X p (Min.min V U) a
  let zero := decode (fun i => F i 0)
  have bound (t : OpenGroup (2*p-1) (Min.min V U))
      (same : forall i, Membership.mem s i -> F i t = F i 0)
      (far : 1 <= Norm.norm (zero - (T t : Complex))) :
      r < Norm.norm (decode (fun i => F i t) - (T t : Complex)) := by
    let y := decode (fun i => F i t)
    have L : Norm.norm (zero - y) < 1-r := by
      rw [norm_sub_rev]
      exact hs t same
    have tr : 1 <= Norm.norm (zero - y) + Norm.norm (y - (T t : Complex)) := by
      refine le_trans far ?_
      exact (congrArg Norm.norm (sub_add_sub_cancel zero y (T t : Complex))).symm.le.trans
        (norm_add_le _ _)
    by_contra! le
    have lt := add_lt_add_of_lt_of_le L le
    rw [sub_add_cancel] at lt
    exact (not_lt_of_ge tr) lt
  refine Exists.intro w (And.intro hw.1 (And.intro hw.2.1
    (And.intro hw.2.2.1 (And.intro ?_ ?_))))
  next =>
    refine Or.elim (hw.2.2.2.2 (fun _ => zero)) (fun h => Or.inl (bound w ?_ h))
      (fun h => Or.inr (bound (-w) ?_ h))
    next =>
      intro i hi
      simpa only [one_smul] using hw.2.2.2.1 1 (Subtype.mk i hi)
    next =>
      intro i hi
      simpa only [neg_smul, one_smul] using hw.2.2.2.1 (-1) (Subtype.mk i hi)
  next =>
    simp only [hw.2.1, hw.2.2.1, Rat.cast_neg, Rat.cast_one, zero_sub, norm_neg, norm_one,
      and_self]

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- An exact finite certificate for the output at zero also
gives finite control at zero. -/
theorem control_of_certificate {I : Type} {M : I -> Type}
    (F : forall i, OpenGroup (2*p-1) (Min.min V U) -> M i)
    (decode : (forall i, M i) -> Complex) (s : Finset I)
    (stop : forall w : OpenGroup (2*p-1) (Min.min V U),
      (forall i, Membership.mem s i -> F i w = F i 0) ->
      decode (fun i => F i w) = decode (fun i => F i 0)) :
    finiteControl X p U V F decode := by
  intro e he
  refine Exists.intro s ?_
  intro w agree
  rw [stop w agree, sub_self, norm_zero]
  exact he

/-- The tuple dimensions, regular sections and finite omitted sets
may vary with the index. There is no common bound on their sizes. -/
def sectionFloor : Prop :=
  forall (I : Type) (n : I -> Nat) (q : forall i, ContinuousMap V (ProbeSpace (n i)))
    (K : forall i, Set (ProbeSpace (n i)))
    (miss : forall i y, Not (Membership.mem (K i) (overlapTuple X (n i) V (q i) U y))),
    (forall i, (K i).Finite) -> (forall i, fromSections X V (n i) (q i)) ->
      recoveryFloor X p hp U V b a
        (M := fun i => (Homology Rat (TopCat.of (Set.compl (K i))) (2*p-1) : Type))
        (fun i => sectionLink X p U V (q i) (K i) (miss i))

set_option maxHeartbeats 1800000 in
include tests hx read in
theorem section_floor : sectionFloor X p hp U V b a := by
  intro I n q K miss fin reg
  exact recovery_floor X p v z hp U V x b a tests hx read
    (M := fun i => (Homology Rat (TopCat.of (Set.compl (K i))) (2*p-1) : Type))
    (fun i => sectionLink X p U V (q i) (K i) (miss i))
    (fun i => (tests.2 V hx).1 (n i) (q i) (K i) (miss i) (fin i) (reg i))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5500 in
/-- Failure forces the recovery obstruction on the very observer
which pays the arithmetic prices, on arbitrarily small charts. -/
theorem hodge_recovery_obstruction (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun s : FilteredSource Y q => Exists fun t : FilteredSource Y q =>
      filteredPair Y q w s t /\
      Exists fun r => r < q /\ Exists fun D => Exists fun y =>
        forcedLinks Y q w r D y pos /\
        forall W, thinCarrier Y q w.val D y W ->
          Exists fun c => fullGerm Y D y W c /\ carrierPrices Y D y W c /\
          Exists fun u => localizedObserver Y q w r D y W c u /\
            jointLift Y q D y W c u /\ linkTests Y q w y pos W c u /\
            forall P : Opens (TopCat.of (ComplexPoint Y)), Membership.mem P c ->
              forall h, readsTransition Y q w.val pos W P h -> sectionFloor Y q pos W P u h := by
  refine Exists.elim (hodge_failure_on_links bad) fun Y hi =>
    Exists.elim hi fun i hs => Exists.elim hs fun sm hpY => Exists.elim hpY fun pr hq =>
    Exists.elim hq fun q hpos => Exists.elim hpos fun pos hlow =>
    Exists.elim hlow.2 fun w hst => Exists.elim hst fun s ht => Exists.elim ht fun t hf =>
    Exists.elim hf.2 fun r hr => Exists.elim hr.2 fun D hy => Exists.elim hy fun y force =>
    Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
      (Exists.intro q (Exists.intro pos (And.intro hlow.1 (Exists.intro w
        (Exists.intro s (Exists.intro t (And.intro hf.1 (Exists.intro r (And.intro hr.1
          (Exists.intro D (Exists.intro y (And.intro force ?_)))))))))))))))
  intro W thin
  refine Exists.elim (force.2.2 W thin).2 fun c hc => Exists.elim hc.2.2 fun u hu =>
    Exists.intro c (And.intro hc.1 (And.intro hc.2.1 (Exists.intro u
      (And.intro hu.1 (And.intro hu.2.1 (And.intro hu.2.2 ?_))))))
  intro P live h read
  exact section_floor Y q w y pos W P c u h hu.2.2 live read

end
end LegendreTensor.Hodge
