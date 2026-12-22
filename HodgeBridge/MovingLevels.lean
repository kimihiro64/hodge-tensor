/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import OpenKernel

/-!
# Algebraic levels from measurements on an analytic open
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) (V : Opens (TopCat.of (ComplexPoint X)))

/-- Only scalar levels on V need to be traces of algebraic closed sets.
Their closures can have arbitrary behavior outside V. -/
def closedLevels (f : V -> Complex) : Prop :=
  forall t : Complex, Exists fun B : Closeds X.left => forall y : V,
    Membership.mem (B : Set X.left) (Point.underlying (X := X) y.val) <-> f y = t

private theorem level_step (q : Nat) (x y : X.left) (hx : (q : ENat) <= Order.coheight x)
    (hy : Membership.mem (closure ({x} : Set X.left)) y) (ne : Not (y = x)) :
    ((q+1 : Nat) : ENat) <= Order.coheight y := by
  have h : y < x := by
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
      (specializes_iff_mem_closure.mpr hy)) ?_
    intro eq
    have same := (Scheme.le_iff_specializes.mp eq).antisymm (specializes_iff_mem_closure.mpr hy)
    exact ne same.eq
  rw [Nat.cast_add, Nat.cast_one]
  exact (add_le_add_left hx 1).trans (Order.coheight_add_one_le h)

variable [IsProjective X.hom]

private def sliceAt (f : V -> Complex) (Z : Closeds X.left) (n : Nat) : Prop :=
  Exists fun bad : Set Complex => bad.Finite /\ forall t, Not (Membership.mem bad t) ->
    Exists fun B : Closeds X.left => codimAtLeast X (n+1) B /\
      forall y : V, Membership.mem (Z : Set X.left) (Point.underlying (X := X) y.val) ->
        f y = t -> Membership.mem (B : Set X.left) (Point.underlying (X := X) y.val)

set_option maxHeartbeats 1000000 in
private theorem level_slice (f : V -> Complex) (hf : closedLevels X V f)
    (Z : Closeds X.left) (n : Nat) (depth : codimAtLeast X n Z) : sliceAt X V f Z n := by
  let := isNoetherian_of_isProjective X
  refine support_induction (fun q x => (q : ENat) <= Order.coheight x)
    (level_step X) (sliceAt X V f) ?_ ?_ ?_ Z n depth
  next =>
    intro k
    refine Exists.intro (Bot.bot : Set Complex) (And.intro Set.finite_empty (fun _ _ =>
      Exists.intro Bot.bot (And.intro (fun _ h => False.elim h) ?_)))
    exact fun _ h => False.elim h
  next =>
    intro D x k gen dx
    by_cases meet : Exists fun a : V =>
      Membership.mem (D : Set X.left) (Point.underlying (X := X) a.val)
    next =>
      refine Exists.elim meet fun a ha =>
        Exists.intro ({f a} : Set Complex) (And.intro (Set.finite_singleton _) ?_)
      intro t good
      refine Exists.elim (hf t) fun C hc => Exists.intro (Min.min D C) (And.intro ?_ ?_)
      next =>
        intro w hw
        refine level_step X k x w dx ?_ ?_
        next => rw [gen.def]; exact hw.1
        next =>
          intro eq
          subst w
          have le := (gen.mem_closed_set_iff C.isClosed).mp hw.2
          exact good ((hc a).mp (le ha)).symm
      next => exact fun y hy eq => And.intro hy ((hc y).mpr eq)
    next =>
      exact Exists.intro (Bot.bot : Set Complex) (And.intro Set.finite_empty (fun _ _ =>
        Exists.intro Bot.bot (And.intro (fun _ h => False.elim h)
          (fun y hy => False.elim (meet (Exists.intro y hy))))))
  next =>
    intro A B k left right _
    refine Exists.elim left fun S hs => Exists.elim right fun T ht =>
      Exists.intro (Max.max S T) (And.intro (hs.1.union ht.1) ?_)
    intro t ok
    refine Exists.elim (hs.2 t (fun h => ok (Or.inl h))) fun C hc =>
      Exists.elim (ht.2 t (fun h => ok (Or.inr h))) fun D hd =>
        Exists.intro (Max.max C D) (And.intro ?_ ?_)
    next => exact fun w h => Or.elim h (hc.1 w) (hd.1 w)
    next =>
      intro y h eq
      exact Or.elim h (fun a => Or.inl (hc.2 y a eq)) (fun b => Or.inr (hd.2 y b eq))

/-- Independent infinite sets of allowed shifts suffice, even though
the finite exceptional set can change after every new equation. -/
theorem select_levels (p : Nat) (f : V -> Fin p -> Complex)
    (levels : forall i, closedLevels X V (fun y => f y i))
    (S : Fin p -> Set Complex) (large : forall i, (S i).Infinite) :
    Exists fun a : Fin p -> Complex => (forall i, Membership.mem (S i) (a i)) /\
      Exists fun Z : Closeds X.left => codimAtLeast X p Z /\
        forall y : V, f y = a ->
          Membership.mem (Z : Set X.left) (Point.underlying (X := X) y.val) := by
  classical
  have chooseShift (s : Finset (Fin p)) :
      Exists fun a : Fin p -> Complex => (forall i, Membership.mem (S i) (a i)) /\
        Exists fun Z : Closeds X.left => codimAtLeast X s.card Z /\
          forall y : V, (forall i, Membership.mem s i -> f y i = a i) ->
            Membership.mem (Z : Set X.left) (Point.underlying (X := X) y.val) := by
    induction s using Finset.induction_on with
    | empty =>
      refine Exists.intro (fun i => (large i).nonempty.choose) (And.intro
        (fun i => (large i).nonempty.choose_spec) (Exists.intro Top.top (And.intro ?_ ?_)))
      next => intro w _; rw [Finset.card_empty, Nat.cast_zero]; exact bot_le
      next => exact fun _ _ => trivial
    | @insert i s hi ih =>
      refine Exists.elim ih fun a ha => Exists.elim ha.2 fun Z hz =>
        Exists.elim (level_slice X V _ (levels i) Z s.card hz.1) fun bad hbad => ?_
      have ex : Exists fun t => Membership.mem (S i) t /\ Not (Membership.mem bad t) := by
        by_contra none
        apply large i
        apply hbad.1.subset
        exact fun t ht =>
          Classical.byContradiction (fun no => none (Exists.intro t (And.intro ht no)))
      refine Exists.elim ex fun t ht => Exists.elim (hbad.2 t ht.2) fun D hd =>
        Exists.intro (Function.update a i t) (And.intro ?_ (Exists.intro D (And.intro ?_ ?_)))
      next =>
        intro j
        by_cases eq : j = i
        next => subst j; rw [Function.update_self]; exact ht.1
        next => rw [Function.update_of_ne eq]; exact ha.1 j
      next => rw [Finset.card_insert_of_notMem hi]; exact hd.1
      next =>
        intro y hy
        apply hd.2 y (hz.2 y ?_)
        next => simpa only [Function.update_self] using hy i (Finset.mem_insert_self _ _)
        next =>
          intro j hj
          have ne : Not (j = i) := fun eq => hi (by rw [<- eq]; exact hj)
          simpa only [Function.update_of_ne ne] using hy j (Finset.mem_insert_of_mem hj)
  refine Exists.elim (chooseShift Finset.univ) fun a ha => Exists.elim ha.2 fun Z hz =>
    Exists.intro a (And.intro ha.1 (Exists.intro Z (And.intro ?_ ?_)))
  next => simpa only [Finset.card_univ, Fintype.card_fin] using hz.1
  next => exact fun y eq => hz.2 y (fun i _ => congrFun eq i)

end
end LegendreTensor.Hodge
