/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FoldCharges

/-!
# Algebraic support from one signed query on each tuple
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



/-- The tuple has one reference and d rows, where d is the old
outside rank. Neither an ambient decoder for every column nor a
preassigned list of coordinate values is part of this input. -/
def markTests (f : V -> Complex) : Prop :=
  let d := Module.finrank Rat (outsideImage X p A)
  forall y : V, forall t : Fin d -> V,
    chargedCenter X p U V A a y -> (forall i, chargedCenter X p U V A a (t i)) ->
    Exists fun b : outsideImage X p A => Exists fun w : Fin d -> outsideImage X p A =>
      fixedLift X p hp U V A a y b /\
      (forall i, fixedLift X p hp U V A a (t i) (w i)) /\
      oneMark X p V A f y t b w

variable (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)

set_option maxHeartbeats 1800000 in
include unit in
/-- The former hypothesis supplies the new single comparison, even
with zero error, on exactly the same lifts. -/
theorem marks_of_parity (read : readsTransition X p v hp U V a)
    (f : V -> Complex) (data : parityTests X p hp U V A a f) :
    markTests X p hp U V A a f := by
  intro y t hy ht
  refine Exists.elim (data y t hy ht) fun b hb => Exists.elim hb fun m hm =>
    Exists.intro b (Exists.intro m (And.intro hm.1 (And.intro hm.2.1 ?_)))
  have lt : Module.finrank Rat (liftKernel X p v A) <
      Module.finrank Rat (outsideImage X p A) := (lift_width X p v A u unit).le
  refine Exists.elim (odd_lift_relation X p v hp U V A a y t b m read hm.1 hm.2.1 lt)
    fun w hw => Exists.elim hw.2 fun j hj =>
    Exists.elim (hm.2.2 (f (t j))) fun L hl =>
    Exists.intro w (And.intro hw.1 (Exists.intro j (And.intro hj (Exists.intro L ?_))))
  let k := fun i => (hl i).choose
  refine Exists.intro (Finset.univ.sum (fun i => w i * k i)) ?_
  have eq : markedError X p V A f y t b m w j L =
      2 * ((Finset.univ.sum (fun i => w i * k i) : Int) : Real) := by
    unfold markedError
    rw [Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hl i).choose_spec, add_sub_cancel_left, Int.cast_mul]
    exact mul_left_comm _ _ _
  rw [eq, sub_self, abs_zero]
  exact zero_lt_one

set_option maxHeartbeats 1700000 in
include unit in
theorem mark_fit (x : V) (f : V -> Complex) (tests : markTests X p hp U V A a f) :
    let d := Module.finrank Rat (outsideImage X p A)
    Exists fun r : Nat => r + 1 = d /\
      Exists fun s : Fin r -> lowSample X p V =>
        germGenerators X p V x s r /\
        (forall m, germGenerators X p V x s m -> r <= m) /\
        fitsCharges X p U V A a s f r d := by
  let r := Module.finrank Rat (liftKernel X p v A)
  have width := lift_width X p v A u unit
  refine Exists.elim (exact_test_capacity X p hp V r) fun s hs =>
    Exists.intro r (And.intro width (Exists.intro s
      (And.intro (hs.2 x).1 (And.intro (hs.2 x).2.1 ?_))))
  unfold markTests at tests
  dsimp only at tests
  rw [<- width] at tests
  rw [<- width]
  intro y t hy ht c
  refine Exists.elim (tests y t hy ht) fun b hb => Exists.elim hb fun w hw =>
    Exists.elim (folded_budget X p V A f y t s hs.1 b w hw.2.2)
      fun F hf => Exists.elim hf fun E he =>
    Exists.intro F (Exists.intro E (And.intro he.1 (And.intro he.2.1 (he.2.2 c))))

def markChart : Prop :=
  Exists fun O : X.left.Opens =>
    (forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val) /\
    Exists fun g : LocalSection X O =>
      let f := fun y : V => Point.evaluate O g y.val
      (forall c : Complex, Exists fun y : V =>
        Membership.mem (cycleComponentSupport X z) y.val /\ Not (f y = c)) /\
      Exists fun b => readsTransition X p v hp U V b /\
      markTests X p hp U V A b f

def markAtlas : Prop :=
  forall y : ComplexPoint X,
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem W y /\
        ((forall t : W, Not (Membership.mem (exceptionSet X A U) t.val)) \/
          markChart X p v hp U W A z)

set_option maxHeartbeats 1800000 in
include unit in
theorem mark_to_germs (data : markAtlas X p v hp U A z) : germAtlas X p v hp U A z := by
  intro y
  refine Exists.elim (data y) fun W hw => Exists.intro W (Exists.intro hw.1 ?_)
  refine Or.imp_right (fun chart => ?_) hw.2
  refine Exists.elim chart fun O ho => Exists.elim ho.2 fun g hg =>
    Exists.elim hg.2 fun b hb =>
    Exists.elim (mark_fit X p v hp U W A b u unit (Subtype.mk y hw.1) _
      hb.2) fun r hr => Exists.elim hr.2 fun s hs =>
    Exists.intro O (And.intro ho.1 (Exists.intro g (And.intro hg.1
      (Exists.intro b (And.intro hb.1 (Exists.intro r (Exists.intro s
        (Exists.intro r (And.intro hs.1 (Exists.intro _ hs.2.2))))))))))

variable (maximal : maximalQuiet X p v A z U)

set_option maxHeartbeats 1900000 in
include maximal in
theorem support_from_mark (k : Nat) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)
    (data : markAtlas X p v hp U A z) :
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
  exact support_from_germs X p v hp U A z maximal k hz u unit
    (mark_to_germs X p v hp U A z u unit data)

end
end LegendreTensor.Hodge
