/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import OpenRefinement

/-!
# The first failed increase of support codimension
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

variable (p : Nat) (v : AmbientClass X (2*p))

/-- The period kills the entire ambient image from the complement. -/
def vanishesOff (A : Closeds X.left) : Prop :=
  forall b, Membership.mem (outsideImage X p A) b -> rationalPeriod X p v b = 0

theorem periods_off_iff (A : Closeds X.left) :
    vanishesOff X p v A <->
    Exists fun c : SupportedClass X (analyticSupport X A) (2*p) =>
      AlgebraicGeometry.ComplexPoint.forgetSupport Rat X (analyticSupport X A) (2*p) c = v := by
  rw [supported_iff_off_periods]
  exact Iff.intro (fun h b hb => h b hb.choose_spec)
    (fun h b hb => h b (Exists.intro le_top hb))

/-- Vary the codimension of the support independently of the degree. -/
def hasDepth (r : Nat) : Prop :=
  Exists fun A => codimAtLeast X r A /\ vanishesOff X p v A

theorem hasDepth_iff_algebraic :
    hasDepth X p v p <-> Membership.mem (algebraicCycleClassSpan X p) v := by
  rw [algebraic_iff_closed_support]
  exact exists_congr fun A => and_congr_right fun _ => periods_off_iff X p v A

theorem first_missing_depth (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v)) :
    Exists fun r : Nat => r < p /\ hasDepth X p v r /\ Not (hasDepth X p v (r+1)) := by
  classical
  have start : hasDepth X p v 0 := by
    refine Exists.intro Top.top (And.intro (fun _ _ => by simp) ?_)
    rw [periods_off_iff, show analyticSupport X Top.top = Top.top from Closeds.ext rfl]
    exact (fullSupportEquiv X (2*p)).surjective v
  let r := Nat.findGreatest (hasDepth X p v) p
  have yes : hasDepth X p v r := Nat.findGreatest_spec (Nat.zero_le p) start
  have lt : r < p := by
    apply lt_of_le_of_ne (Nat.findGreatest_le (P := hasDepth X p v) p)
    intro h
    change r = p at h
    rw [h] at yes
    exact bad ((hasDepth_iff_algebraic X p v).mp yes)
  exact Exists.intro r (And.intro lt (And.intro yes fun h =>
    (Nat.not_succ_le_self r) (Nat.le_findGreatest (P := hasDepth X p v) lt h)))

/-- The algebraic closure of one generic point. -/
def pointClosed (z : X.left) : Closeds X.left :=
  Closeds.mk (closure ({z} : Set X.left)) isClosed_closure

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem depth_union {r : Nat} {A B : Closeds X.left}
    (ha : codimAtLeast X r A) (hb : codimAtLeast X r B) :
    codimAtLeast X r (Max.max A B) :=
  fun y hy => Or.elim hy (ha y) (hb y)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem weaken_depth {r s : Nat} {A : Closeds X.left} (le : r <= s)
    (h : codimAtLeast X s A) : codimAtLeast X r A :=
  fun y hy => (ENat.natCast_le_natCast.mpr le).trans (h y hy)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem point_depth (r : Nat) (z : X.left) (hz : (r : ENat) <= Order.coheight z) :
    codimAtLeast X r (pointClosed X z) :=
  fun _ hy => hz.trans (Order.coheight_anti
    (Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)))

variable (r : Nat)

private def afterDeeper (A : Closeds X.left) : Prop :=
  Exists fun D => codimAtLeast X (r+1) D /\ vanishesOff X p v (Max.max A D)

set_option maxHeartbeats 900000 in
private theorem last_component (start : hasDepth X p v r)
    (stop : Not (hasDepth X p v (r+1))) :
    Exists fun A => codimAtLeast X r A /\ Not (afterDeeper X p v r A) /\
      Exists fun z : X.left => (r : ENat) <= Order.coheight z /\
        afterDeeper X p v r (Max.max (pointClosed X z) A) := by
  classical
  let := isNoetherian_of_isProjective X
  refine Exists.elim start fun T ht => ?_
  refine Exists.elim (NoetherianSpace.exists_finset_irreducible T) fun S hS => ?_
  have first (s : Finset (Closeds X.left)) (le : s.sup id <= T)
      (irr : forall A, Membership.mem s A -> IsIrreducible (A : Set X.left))
      (hit : afterDeeper X p v r (s.sup id)) :
      Exists fun A => codimAtLeast X r A /\ Not (afterDeeper X p v r A) /\
        Exists fun z : X.left => (r : ENat) <= Order.coheight z /\
          afterDeeper X p v r (Max.max (pointClosed X z) A) := by
    induction s using Finset.induction_on with
    | empty =>
      refine False.elim (stop ?_)
      simpa only [afterDeeper, Finset.sup_empty, bot_sup_eq, hasDepth] using hit
    | @insert B s _ ih =>
      rw [Finset.sup_insert, id_eq] at le hit
      let A := s.sup id
      have al : A <= T := le_sup_right.trans le
      by_cases good : afterDeeper X p v r A
      next => exact ih al (fun C hc => irr C (Finset.mem_insert_of_mem hc)) good
      have ir := irr B (Finset.mem_insert_self _ _)
      let z := ir.genericPoint
      have hz : IsGenericPoint z (B : Set X.left) := ir.isGenericPoint_genericPoint B.isClosed
      have eq : pointClosed X z = B := Closeds.ext hz.def
      refine Exists.intro A (And.intro (fun y hy => ht.1 y (al hy)) (And.intro good
        (Exists.intro z (And.intro (ht.1 z (le (Or.inl hz.mem))) ?_))))
      rw [eq]
      exact hit
  refine first S hS.2.ge (fun a ha => hS.1 (Subtype.mk a ha)) ?_
  rw [<- hS.2]
  refine Exists.intro Bot.bot (And.intro (fun _ h => False.elim h) ?_)
  rw [sup_bot_eq]
  exact ht.2

omit [IsProjective X.hom] in
private theorem depth_finite (x : X.left) :
    Exists fun p : Nat => Order.coheight x = p := by
  refine Exists.elim (Smooth.exists_smoothOfRelativeDimension X.hom) (fun d hd => ?_)
  have h := SmoothOfRelativeDimension.coheight_le_complex (f := X.hom) (d := d) x
  have fin : Not (Order.coheight x = Top.top) :=
    ne_of_lt (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top d)))
  exact Exists.intro _ (ENat.natCast_toNat fin).symm

/-- A single component at the exact stalled codimension suffices
on a suitable open, where no deeper exclusion kills the restriction. -/
theorem isolate_component (start : hasDepth X p v r)
    (stop : Not (hasDepth X p v (r+1))) :
    Exists fun A => codimAtLeast X r A /\
      (forall D, codimAtLeast X (r+1) D -> Not (vanishesOff X p v (Max.max A D))) /\
      Exists fun z : X.left => Order.coheight z = r /\
        vanishesOff X p v (Max.max A (pointClosed X z)) := by
  refine Exists.elim (last_component X p v r start stop) fun B hb =>
    Exists.elim hb.2.2 fun z hz => Exists.elim hz.2 fun C hc => ?_
  let A := Max.max B C
  have no (D) (hd : codimAtLeast X (r+1) D) : Not (vanishesOff X p v (Max.max A D)) := by
    intro h
    apply hb.2.1
    refine Exists.intro (Max.max C D) (And.intro (depth_union X hc.1 hd) ?_)
    rw [<- sup_assoc]
    exact h
  have off : vanishesOff X p v (Max.max A (pointClosed X z)) := by
    rw [sup_comm, show A = Max.max B C from rfl, <- sup_assoc]
    exact hc.2
  refine Exists.intro A (And.intro (depth_union X hb.1
    (weaken_depth X (Nat.le_succ r) hc.1)) (And.intro no (Exists.intro z (And.intro ?_ off))))
  refine Exists.elim (depth_finite X z) fun m hm => ?_
  have le := ENat.natCast_le_natCast.mp (hz.1.trans hm.le)
  by_cases lt : r < m
  next => exact False.elim (no _ (point_depth X (r+1) z
    ((ENat.natCast_le_natCast.mpr lt).trans hm.ge)) off)
  exact hm.trans (congrArg Nat.cast (le_antisymm (le_of_not_gt lt) le))

end
end LegendreTensor.Hodge
