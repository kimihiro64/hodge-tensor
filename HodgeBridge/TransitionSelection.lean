/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TransitionFibers

/-!
# Selecting finitely many exceptional fibers by homology
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

local macro "zornPatch" : term =>
  return Lean.mkIdent (Lean.Name.str .anonymous "zorn_le_nonempty\u2080")

section Extension

variable {T : TopCat.{0}} (n : Nat) (x : OpenGroup n (Top.top : Opens T))

private theorem on_larger {A B : Opens T} (le : A <= B)
    (a : representedIn n A Top.top x) : representedIn n B Top.top x := by
  refine Exists.elim a fun _ hi => Exists.elim hi fun u hu => ?_
  refine Exists.intro le_top (Exists.intro (openHomologyMap n le u) ?_)
  exact (DFunLike.congr_fun (openHomologyMap_comp n le
    (show B <= Top.top from le_top)) u).symm.trans hu

/-- Every increasing union where the observer is absent still misses
it. A homology class is supported on finitely many patches. -/
private theorem extend_absent (U : Opens T) (miss : Not (representedIn n U Top.top x)) :
    Exists fun W : Opens T => U <= W /\
      Maximal (fun A => Not (representedIn n A Top.top x)) W := by
  classical
  let S : Set (Opens T) := {A | Not (representedIn n A Top.top x)}
  refine zornPatch S ?_ U miss
  intro c hc chain y hy
  let V := fun i : c => i.val
  let R := iSup V
  have sub (i : c) : V i <= R := le_iSup V i
  have base := sub (Subtype.mk y hy)
  refine Exists.intro R (And.intro ?_ (fun z hz => sub (Subtype.mk z hz)))
  intro lift
  have cover (a : T) (ha : Membership.mem R a) :
      Membership.mem y a \/ Exists fun i => Membership.mem (V i) a :=
    Or.inr (Opens.mem_iSup.mp ha)
  refine Exists.elim lift fun _ hi => Exists.elim hi fun u hu => ?_
  refine Exists.elim (finite_open_carrier base sub cover n u) fun s hs =>
    Exists.elim hs fun d hd => ?_
  have directed : Directed (fun A B : Opens T => A <= B) V := by
    intro i j
    refine Exists.elim (chain.directedOn i.val i.property j.val j.property)
      fun w hw => Exists.intro (Subtype.mk w hw.1) hw.2
  let i : c := Subtype.mk y hy
  have : Nonempty c := Nonempty.intro i
  refine Exists.elim (directed.finset_le (insert i s)) fun j hj' => ?_
  have hj : addPatches y V s <= V j :=
    sup_le (hj' i (Finset.mem_insert_self _ _))
      (Finset.sup_le fun k hk => hj' k (Finset.mem_insert_of_mem hk))
  apply hc j.property
  apply on_larger n x hj
  refine Exists.intro le_top (Exists.intro d ?_)
  exact (DFunLike.congr_fun (openHomologyMap_comp n (patches_le base sub s)
    (show R <= Top.top from le_top)) d).trans ((congrArg (openHomologyMap n
      (show R <= Top.top from le_top)) hd).trans hu)

/-- The missed set cannot split into two relatively open pieces. Otherwise
the two larger opens admit lifts and the lifts agree on the whole space. -/
theorem connected_defect (U : Opens T) (miss : Not (representedIn n U Top.top x)) :
    Exists fun W : Opens T => U <= W /\ Not (representedIn n W Top.top x) /\
      _root_.IsPreconnected (Set.compl (W : Set T)) := by
  refine Exists.elim (extend_absent n x U miss) fun W hw =>
    Exists.intro W (And.intro hw.1 (And.intro hw.2.1 ?_))
  intro a b ha hb cover hitA hitB
  by_contra sep
  have more (s : Set T) (hs : IsOpen s)
      (hit : (Set.inter (Set.compl (W : Set T)) s).Nonempty) :
      representedIn n (Max.max W (Opens.mk s hs)) Top.top x := by
    by_contra no
    have le := hw.2.2 no (show W <= Max.max W (Opens.mk s hs) from le_sup_left)
    refine Exists.elim hit fun y hy => hy.1 (le (Or.inr hy.2))
  let A := Max.max W (Opens.mk a ha)
  let B := Max.max W (Opens.mk b hb)
  have full : Max.max A B = Top.top := by
    apply top_unique
    intro z _
    by_cases h : Membership.mem W z
    next => exact Or.inl (Or.inl h)
    next => exact Or.elim (cover h) (fun t => Or.inl (Or.inr t)) (fun t => Or.inr (Or.inr t))
  have small : Min.min A B <= W := by
    intro z hz
    by_contra h
    exact sep (Exists.intro z (And.intro h
      (And.intro (Or.resolve_left hz.1 h) (Or.resolve_left hz.2 h))))
  apply hw.2.1
  apply on_larger n x small
  refine representedIn_inf n (more a ha hitA) (more b hb hitB) ?_
  rw [full]
  intro le
  exact (homologyRange_top (X := T) (n+2)).2 n (by omega)

end Extension

variable {Y : CycleBase} (f : Quiver.Hom X Y)
    (U : Opens (TopCat.of (ComplexPoint X)))

/-- Only count classes that reach the ambient space. -/
def reaching : Submodule Rat (PeriodDomain X p) :=
  LinearMap.range (openHomologyMap (2*p)
    (show U <= (Top.top : Opens (TopCat.of (ComplexPoint X))) from le_top))

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem mem_reaching (x : PeriodDomain X p) :
    Membership.mem (reaching X p U) x <-> representedIn (2*p) U Top.top x :=
  Iff.intro (fun h => Exists.intro le_top h) (fun h => h.choose_spec)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem reaching_mono {A B : Opens (TopCat.of (ComplexPoint X))} (le : A <= B) :
    reaching X p A <= reaching X p B := by
  intro x hx
  exact (mem_reaching X p B x).mpr
    (on_larger (2*p) x le ((mem_reaching X p A x).mp hx))

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem omitted_anti {A B : Opens (TopCat.of (ComplexPoint X))} (le : A <= B) :
    omitted X f B <= omitted X f A :=
  Set.image_mono (Set.compl_subset_compl.mpr le)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem omitted_meet (A B : Opens (TopCat.of (ComplexPoint X))) :
    omitted X f (Min.min A B) = Union.union (omitted X f A) (omitted X f B) := by
  unfold omitted
  rw [<- Set.image_union]
  congr 1
  ext z
  change Not (Membership.mem A z /\ Membership.mem B z) <->
    Not (Membership.mem A z) \/ Not (Membership.mem B z)
  tauto

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- One new exceptional value suffices to lower the rank strictly
while keeping the original open. No finiteness of its complement is needed. -/
theorem step_fiber (thin : IsTotallyDisconnected (omitted X f U))
    {W : Opens (TopCat.of (ComplexPoint X))} (_le : U <= W)
    (gap : Not (reaching X p W <= reaching X p U)) :
    Exists fun D : Opens (TopCat.of (ComplexPoint X)) =>
      U <= D /\ (omitted X f D).Subsingleton /\
        reaching X p (Min.min W D) < reaching X p W := by
  have haveX : Exists fun x : PeriodDomain X p =>
      Membership.mem (reaching X p W) x /\ Not (Membership.mem (reaching X p U) x) := by
    by_contra! none
    exact gap fun _ hy => none _ hy
  refine Exists.elim haveX fun x hx => ?_
  have miss := mt (mem_reaching X p U x).mpr hx.2
  refine Exists.elim (connected_defect (2*p) x U miss) fun D hd =>
    Exists.intro D (And.intro hd.1 (And.intro ?_ ?_))
  next =>
    exact thin _ (omitted_anti X f hd.1)
      (hd.2.2.image (Point.map f) (Point.continuous_map f).continuousOn)
  next =>
    refine lt_of_le_not_ge (reaching_mono X p inf_le_left) ?_
    intro eq
    exact hd.2.1 ((mem_reaching X p D x).mp
      ((reaching_mono X p (show Min.min W D <= D from inf_le_right)) (eq hx.1)))

set_option maxHeartbeats 1600000 in
/-- Select the fibers once for the whole space of readings killed on U.
The count is at most the rational codimension of the original image. -/
theorem select_fibers (thin : IsTotallyDisconnected (omitted X f U)) :
    Exists fun D : Opens (TopCat.of (ComplexPoint X)) =>
      U <= D /\ (omitted X f D).Finite /\
        reaching X p D = reaching X p U /\
        (omitted X f D).ncard + Module.finrank Rat (reaching X p U) <=
          Module.finrank Rat (PeriodDomain X p) := by
  have finite : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  have go (n : Nat) (W : Opens (TopCat.of (ComplexPoint X))) (le : U <= W)
      (fin : (omitted X f W).Finite)
      (bound : (omitted X f W).ncard + Module.finrank Rat (reaching X p W) <= n) :
      Exists fun D : Opens (TopCat.of (ComplexPoint X)) =>
        U <= D /\ (omitted X f D).Finite /\ reaching X p D = reaching X p U /\
          (omitted X f D).ncard + Module.finrank Rat (reaching X p U) <= n := by
    suffices loop : forall k : Nat, forall A : Opens (TopCat.of (ComplexPoint X)),
        U <= A -> (omitted X f A).Finite ->
        Module.finrank Rat (reaching X p A) <= k ->
        (omitted X f A).ncard + Module.finrank Rat (reaching X p A) <= n ->
        Exists fun D : Opens (TopCat.of (ComplexPoint X)) =>
          U <= D /\ (omitted X f D).Finite /\ reaching X p D = reaching X p U /\
            (omitted X f D).ncard + Module.finrank Rat (reaching X p U) <= n by
      exact loop _ W le fin le_rfl bound
    intro k
    induction k with
    | zero =>
      intro A l h low cost
      by_cases done : reaching X p A <= reaching X p U
      next =>
        have eq := le_antisymm done (reaching_mono X p l)
        exact Exists.intro A (And.intro l (And.intro h
          (And.intro eq (by rw [<- eq]; exact cost))))
      next =>
        refine Exists.elim (step_fiber X p f U thin l done) fun D hd => ?_
        exact False.elim ((Nat.not_lt_zero _)
          ((Submodule.finrank_lt_finrank_of_lt hd.2.2).trans_le low))
    | succ k ih =>
      intro A l h low cost
      by_cases done : reaching X p A <= reaching X p U
      next =>
        have eq := le_antisymm done (reaching_mono X p l)
        exact Exists.intro A (And.intro l (And.intro h
          (And.intro eq (by rw [<- eq]; exact cost))))
      next =>
        refine Exists.elim (step_fiber X p f U thin l done) fun D hd => ?_
        have lt := Submodule.finrank_lt_finrank_of_lt hd.2.2
        have fs := hd.2.1.finite
        have lim : (omitted X f D).ncard <= 1 := by
          let := fs.fintype
          exact Set.ncard_le_one_iff_subsingleton.mpr hd.2.1
        refine ih (Min.min A D) (le_inf l hd.1) ?_ (Nat.le_of_lt_succ (lt.trans_le low)) ?_
        next => rw [omitted_meet]; exact h.union fs
        next =>
          rw [omitted_meet]
          have add := Set.ncard_union_le (omitted X f A) (omitted X f D)
          omega
  have emp : omitted X f Top.top = EmptyCollection.emptyCollection := by
    ext y
    exact Iff.intro (fun h => Exists.elim h fun a ha => False.elim (ha.1 trivial))
      (fun h => False.elim h)
  refine go _ Top.top le_top ?_ ?_
  next => rw [emp]; exact Set.finite_empty
  next =>
    rw [emp, Set.ncard_empty, zero_add]
    exact Submodule.finrank_le _

end
end LegendreTensor.Hodge
