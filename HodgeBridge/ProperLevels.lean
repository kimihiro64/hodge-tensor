/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import AnalyticRefinement

/-!
# Choosing finite tests in proper position relative to an omitted set
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) (V : Opens (TopCat.of (ComplexPoint X)))

private theorem depth_step (q : Nat) (x y : X.left) (hx : (q : ENat) <= Order.coheight x)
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

private def sliceCover (f : V -> Complex) (Z : Closeds X.left) (n : Nat) : Prop :=
  Exists fun bad : Set Complex => bad.Finite /\ forall t, Not (Membership.mem bad t) ->
    Exists fun B : Closeds X.left => codimAtLeast X (n+1) B /\
      forall y : V, Membership.mem (Z : Set X.left) (Point.underlying (X := X) y.val) ->
        f y = t -> Membership.mem (B : Set X.left) (Point.underlying (X := X) y.val)

set_option maxHeartbeats 1000000 in
private theorem cut_cover (f : V -> Complex) (hf : closedLevels X V f)
    (Z : Closeds X.left) (n : Nat) (depth : codimAtLeast X n Z) : sliceCover X V f Z n := by
  let := isNoetherian_of_isProjective X
  refine support_induction (fun q x => (q : ENat) <= Order.coheight x)
    (depth_step X) (sliceCover X V f) ?_ ?_ ?_ Z n depth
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
        refine depth_step X k x w dx ?_ ?_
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

/-- Discard all components contained in A before closing the part
away from A. This gives a bound at the boundary of the analytic open. -/
private theorem trim_cover (A D : Closeds X.left) (n : Nat) (hd : codimAtLeast X n D) :
    Exists fun E : Closeds X.left => codimAtLeast X n E /\
      codimAtLeast X (n+1) (Min.min A E) /\
      forall y : X.left, Membership.mem (D : Set X.left) y ->
        Not (Membership.mem (A : Set X.left) y) -> Membership.mem (E : Set X.left) y := by
  let := isNoetherian_of_isProjective X
  let P := fun (B : Closeds X.left) (k : Nat) =>
    Exists fun E : Closeds X.left => codimAtLeast X k E /\
      codimAtLeast X (k+1) (Min.min A E) /\
      forall y : X.left, Membership.mem (B : Set X.left) y ->
        Not (Membership.mem (A : Set X.left) y) -> Membership.mem (E : Set X.left) y
  refine support_induction (fun q x => (q : ENat) <= Order.coheight x)
    (depth_step X) P ?_ ?_ ?_ D n hd
  next =>
    exact fun _ => Exists.intro Bot.bot (And.intro (fun _ h => False.elim h)
      (And.intro (fun _ h => False.elim h.2) (fun _ h => False.elim h)))
  next =>
    intro B x k gen dx
    by_cases mem : Membership.mem (A : Set X.left) x
    next =>
      have le := (gen.mem_closed_set_iff A.isClosed).mp mem
      exact Exists.intro Bot.bot (And.intro (fun _ h => False.elim h)
        (And.intro (fun _ h => False.elim h.2) (fun _ h no => False.elim (no (le h)))))
    next =>
      refine Exists.intro B (And.intro ?_ (And.intro ?_ (fun _ h _ => h)))
      next =>
        intro y hy
        by_cases eq : y = x
        next => subst y; exact dx
        next =>
          exact (ENat.natCast_le_natCast.mpr (Nat.le_succ k)).trans
            (depth_step X k x y dx (by rw [gen.def]; exact hy) eq)
      next =>
        intro y hy
        exact depth_step X k x y dx (by rw [gen.def]; exact hy.2)
          (fun eq => mem (by rw [<- eq]; exact hy.1))
  next =>
    intro B C k left right _
    refine Exists.elim left fun M hm => Exists.elim right fun N hn =>
      Exists.intro (Max.max M N) (And.intro ?_ (And.intro ?_ ?_))
    next => exact fun y hy => Or.elim hy (hm.1 y) (hn.1 y)
    next =>
      exact fun y hy => Or.elim hy.2 (fun h => hm.2.1 y (And.intro hy.1 h))
        (fun h => hn.2.1 y (And.intro hy.1 h))
    next =>
      exact fun y hy no => Or.elim hy (fun h => Or.inl (hm.2.2 y h no))
        (fun h => Or.inr (hn.2.2 y h no))

variable (p : Nat) (q : ContinuousMap V (ProbeSpace p)) (A : Closeds X.left)

set_option maxHeartbeats 1400000 in
/-- Each new shift avoids the bad values for both the ambient
intersection and its trace in A. The two covers can differ at infinity. -/
private theorem two_covers (depth : codimAtLeast X 1 A)
    (levels : forall i, closedLevels X V (fun y => q y i))
    (S : Fin p -> Set Complex) (large : forall i, (S i).Infinite) (s : Finset (Fin p)) :
    Exists fun a : Fin p -> Complex => (forall i, Membership.mem (S i) (a i)) /\
      Exists fun B : Closeds X.left => Exists fun C : Closeds X.left =>
        codimAtLeast X s.card B /\ codimAtLeast X (s.card+1) C /\
        forall y : V, (forall i, Membership.mem s i -> q y i = a i) ->
          let t := Point.underlying (X := X) y.val
          Membership.mem (B : Set X.left) t /\
          (Membership.mem (A : Set X.left) t -> Membership.mem (C : Set X.left) t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Exists.intro (fun i => (large i).nonempty.choose) (And.intro
      (fun i => (large i).nonempty.choose_spec) (Exists.intro Top.top (Exists.intro A
        (And.intro ?_ (And.intro depth (fun _ _ => And.intro trivial id))))))
    intro w _
    rw [Finset.card_empty, Nat.cast_zero]
    exact bot_le
  | @insert i s hi ih =>
    refine Exists.elim ih fun a ha => Exists.elim ha.2 fun B hb => Exists.elim hb fun C hc =>
      Exists.elim (cut_cover X V _ (levels i) B s.card hc.1) fun F hf =>
      Exists.elim (cut_cover X V _ (levels i) C (s.card+1) hc.2.1) fun G hg => ?_
    have ex : Exists fun t => Membership.mem (S i) t /\ Not (Membership.mem (Max.max F G) t) := by
      by_contra none
      apply large i
      apply (hf.1.union hg.1).subset
      exact fun t ht =>
        Classical.byContradiction (fun no => none (Exists.intro t (And.intro ht no)))
    refine Exists.elim ex fun t ht => Exists.elim (hf.2 t (fun h => ht.2 (Or.inl h))) fun D hd =>
      Exists.elim (hg.2 t (fun h => ht.2 (Or.inr h))) fun E he =>
      Exists.intro (Function.update a i t) (And.intro ?_ (Exists.intro D (Exists.intro E ?_)))
    next =>
      intro j
      by_cases eq : j = i
      next => subst j; rw [Function.update_self]; exact ht.1
      next => rw [Function.update_of_ne eq]; exact ha.1 j
    next =>
      rw [Finset.card_insert_of_notMem hi]
      refine And.intro hd.1 (And.intro he.1 ?_)
      intro y hy
      have eq : q y i = t := by
        simpa only [Function.update_self] using hy i (Finset.mem_insert_self _ _)
      have prev := hc.2.2 y (by
        intro j hj
        have ne : Not (j = i) := fun e => hi (by rw [<- e]; exact hj)
        simpa only [Function.update_of_ne ne] using hy j (Finset.mem_insert_of_mem hj))
      exact And.intro (hd.2 y prev.1 eq) (fun mem => he.2 y (prev.2 mem) eq)

set_option maxHeartbeats 1200000 in
/-- The same tuple level has both required depths after taking its
Zariski closure on X, including all points outside the test patch. -/
theorem dense_proper_levels (depth : codimAtLeast X 1 A)
    (levels : forall i, closedLevels X V (fun y => q y i)) (a : ProbeSpace p)
    (r : Real) (hr : 0 < r) : Exists fun b =>
      (codimAtLeast X p (levelClosure X p V q b) /\
       codimAtLeast X (p+1) (Min.min A (levelClosure X p V q b))) /\
      Membership.mem (Metric.ball a r) b := by
  let S := fun i => Metric.ball (a i) r
  have inf (i) : (S i).Infinite := infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hr)
  refine Exists.elim (two_covers X V p q A depth levels S inf Finset.univ) fun b hb =>
    Exists.elim hb.2 fun B hB => Exists.elim hB fun C hC => Exists.intro b (And.intro ?_ ?_)
  next =>
    simp only [Finset.card_univ, Fintype.card_fin] at hC
    refine Exists.elim (trim_cover X A B p hC.1) fun E he => ?_
    have sub : levelClosure X p V q b <= Max.max E C := by
      apply closure_minimal _ (Max.max E C).isClosed
      intro z h
      refine Exists.elim h fun y hy => ?_
      rw [<- hy.2]
      have point := hC.2.2 y (fun i _ => congrFun hy.1 i)
      by_cases mem : Membership.mem (A : Set X.left) (Point.underlying (X := X) y.val)
      next => exact Or.inr (point.2 mem)
      next => exact Or.inl (he.2.2 _ point.1 mem)
    constructor
    next =>
      exact fun z hz => Or.elim (sub hz) (he.1 z)
        (fun h => (ENat.natCast_le_natCast.mpr (Nat.le_succ p)).trans (hC.2.1 z h))
    next =>
      exact fun z hz => Or.elim (sub hz.2) (fun h => he.2.1 z (And.intro hz.1 h)) (hC.2.1 z)
  next =>
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    exact fun i => Metric.mem_ball.mp (hb.1 i)

end
end LegendreTensor.Hodge
