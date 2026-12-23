/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LocusRank

/-!
# A family of quiet opens allowing different algebraic deletions
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (A : Closeds X.left) (z : X.left)

abbrev PatchOpen := Opens (TopCat.of (ComplexPoint X))

def stratumCut (D : Closeds X.left) : Prop :=
  D <= pointClosed X z /\ Not (Membership.mem (D : Set X.left) z)

def afterCut (W : PatchOpen X) : Prop :=
  Exists fun D => stratumCut X z D /\
    quietOn X p v (Min.min W (outside X (Max.max A D)))

/-- Different finite groups of opens can use different cuts.
No common cut on the infinite union is assumed. -/
def quietFamily (F : Set (PatchOpen X)) : Prop :=
  Membership.mem F (away X A z) /\
  (forall W, Membership.mem F W -> afterCut X p v A z W) /\
    forall V, Membership.mem F V -> forall W, Membership.mem F W ->
      Exists fun T => Membership.mem F T /\ V <= T /\ W <= T

variable (F : Set (PatchOpen X))

set_option maxHeartbeats 1600000 in
private theorem largest_family (off : vanishesOff X p v (Max.max A (pointClosed X z))) :
    Exists fun B : Subtype (quietFamily X p v A z) =>
      forall C : Subtype (quietFamily X p v A z), B <= C -> C <= B := by
  let Q := Subtype (quietFamily X p v A z)
  let V := away X A z
  have base : quietOn X p v V := fun d => off _ (Exists.intro d rfl)
  have start : quietFamily X p v A z ({V} : Set (PatchOpen X)) := by
    refine And.intro rfl (And.intro ?_ ?_)
    next =>
      intro W h
      have eq : W = V := h
      rw [eq]
      exact Exists.intro Bot.bot (And.intro (And.intro bot_le (fun m => m))
        (quietOn.shrink X p v base inf_le_left))
    next =>
      intro W hw T ht
      exact Exists.intro V (And.intro rfl (And.intro (le_of_eq hw) (le_of_eq ht)))
  have ne : Nonempty Q := Nonempty.intro (Subtype.mk _ start)
  have bound (c : Set Q) (chain : IsChain (fun a b => a <= b) c) (hn : c.Nonempty) :
      BddAbove c := by
    let G : Set (PatchOpen X) := {W | Exists fun B : Q => Membership.mem c B /\
      Membership.mem B.val W}
    have hg : quietFamily X p v A z G := by
      refine And.intro ?_ (And.intro ?_ ?_)
      next => exact Exists.elim hn fun B h => Exists.intro B (And.intro h B.property.1)
      next =>
        intro W hw
        exact Exists.elim hw fun B h => B.property.2.1 W h.2
      next =>
        intro W hw T ht
        refine Exists.elim hw fun B hb => Exists.elim ht fun C hc =>
          Exists.elim (chain.directedOn _ hb.1 _ hc.1) fun D hd =>
          Exists.elim (D.property.2.2 W (hd.2.1 hb.2) T (hd.2.2 hc.2)) fun R hr =>
          Exists.intro R (And.intro (Exists.intro D (And.intro hd.1 hr.1)) hr.2)
    refine Exists.intro (Subtype.mk G hg) ?_
    intro B h W hw
    exact Exists.intro B (And.intro h hw)
  refine Exists.elim (zorn_le_nonempty bound) fun B hb =>
    Exists.intro B (fun C le => hb le)

private theorem add_open (fam : quietFamily X p v A z F)
    (N : PatchOpen X) (ok : forall W, Membership.mem F W -> afterCut X p v A z (Max.max W N)) :
    Exists fun G => quietFamily X p v A z G /\ F <= G /\
      Exists fun T => Membership.mem G T /\ N <= T := by
  let G : Set (PatchOpen X) := {W | Membership.mem F W \/
    Exists fun V => Membership.mem F V /\ W = Max.max V N}
  have sub : F <= G := fun _ h => Or.inl h
  have add (W) (h : Membership.mem F W) : Membership.mem G (Max.max W N) :=
    Or.inr (Exists.intro W (And.intro h rfl))
  have major (W) (h : Membership.mem G W) :
      Exists fun V => Membership.mem F V /\ W <= Max.max V N := by
    refine Or.elim h (fun m => Exists.intro W (And.intro m le_sup_left)) ?_
    intro e
    exact Exists.elim e fun V hv => Exists.intro V (And.intro hv.1 hv.2.le)
  refine Exists.intro G (And.intro (And.intro (sub fam.1) (And.intro ?_ ?_))
    (And.intro sub (Exists.intro _ (And.intro (add _ fam.1) le_sup_right))))
  next =>
    intro W hw
    refine Or.elim hw (fam.2.1 W) (fun e => Exists.elim e fun V hv => ?_)
    rw [hv.2]
    exact ok V hv.1
  next =>
    intro W hw T ht
    refine Exists.elim (major W hw) fun V hv => Exists.elim (major T ht) fun R hr =>
      Exists.elim (fam.2.2 V hv.1 R hr.1) fun B hb =>
      Exists.intro _ (And.intro (add _ hb.1) (And.intro
        (hv.2.trans (sup_le_sup hb.2.1 le_rfl)) (hr.2.trans (sup_le_sup hb.2.2 le_rfl))))

set_option maxHeartbeats 1600000 in
/-- A single point sees failure of every enlargement, even with
a fresh proper deletion from the whole enlarged open. -/
theorem resistant_point (off : vanishesOff X p v (Max.max A (pointClosed X z)))
    (no : Not (afterCut X p v A z Top.top)) :
    Exists fun G => quietFamily X p v A z G /\
      Exists fun x : ComplexPoint X => forall N : PatchOpen X, Membership.mem N x ->
        Exists fun W => Membership.mem G W /\ Not (afterCut X p v A z (Max.max W N)) := by
  classical
  refine Exists.elim (largest_family X p v A z off) fun B maximal =>
    Exists.intro B.val (And.intro B.property ?_)
  by_contra! all
  have coverAt (x : ComplexPoint X) :
      Exists fun W : B.val => Membership.mem W.val x := by
    refine Exists.elim (all x) fun N hn =>
      Exists.elim (add_open X p v A z B.val B.property N hn.2) fun G hg =>
      Exists.elim hg.2.2 fun T ht => ?_
    have le := maximal (Subtype.mk G hg.1) hg.2.1
    exact Exists.intro (Subtype.mk T (le ht.1)) (ht.2 hn.1)
  let W (i : B.val) := i.val
  have cover : Set.univ <= Set.iUnion (fun i => (W i : Set (ComplexPoint X))) :=
    fun x _ => Set.mem_iUnion.mpr (coverAt x)
  have ne : Nonempty B.val := Nonempty.intro (Subtype.mk _ B.property.1)
  have dir : Directed (fun a b => a <= b) W := by
    intro i j
    refine Exists.elim (B.property.2.2 _ i.property _ j.property) fun R hr =>
      Exists.intro (Subtype.mk R hr.1) hr.2
  refine Exists.elim (isCompact_univ.elim_finite_subcover _ (fun i => (W i).isOpen) cover)
    fun t ht => Exists.elim (dir.finset_le t) fun i hi => ?_
  have eq : W i = Top.top := top_unique (by
    intro y _
    refine Exists.elim (Set.mem_iUnion.mp (ht (Set.mem_univ y))) fun j hj =>
      Exists.elim (Set.mem_iUnion.mp hj) fun h m => hi j h m)
  apply no
  rw [<- eq]
  exact B.property.2.1 _ i.property

end
end LegendreTensor.Hodge
