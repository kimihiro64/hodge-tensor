/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import MatchedEvaluation

/-!
# A relatively compact carrier inside the punctured overlap
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsProjective X.hom]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4600 in
/-- Keep the closure strictly inside the allowed open, so that maps
with poles off the open can be tested on a compact subspace. -/
theorem inner_carrier (W : PatchOpen X) (n : Nat) (w : OpenGroup n W) :
    Exists fun H : PatchOpen X =>
      IsCompact (closure (H : Set (ComplexPoint X))) /\
      closure (H : Set (ComplexPoint X)) <= (W : Set (ComplexPoint X)) /\
      Exists fun i : H <= W => Exists fun t => openHomologyMap n i t = w := by
  classical
  let Y := TopCat.of (ComplexPoint X)
  let I := Subtype (fun H : Opens Y => closure (H : Set Y) <= (W : Set Y))
  let V : I -> Opens Y := fun i => i.val
  have sub (i : I) : V i <= W := Set.Subset.trans subset_closure i.property
  have cover (y : Y) (hy : Membership.mem W y) :
      Membership.mem (Bot.bot : Opens Y) y \/ Exists fun i => Membership.mem (V i) y := by
    refine Exists.elim (normal_exists_closure_subset (isClosed_singleton (x := y)) W.isOpen
      (Set.singleton_subset_iff.mpr hy)) fun s hs => ?_
    exact Or.inr (Exists.intro (Subtype.mk (Opens.mk s hs.1) hs.2.2)
      (hs.2.1 (Set.mem_singleton y)))
  have bound (s : Finset I) : closure ((s.sup V : Opens Y) : Set Y) <= (W : Set Y) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      change closure ({} : Set Y) <= _
      rw [closure_empty]
      exact Set.empty_subset _
    | @insert i s hi ih =>
      rw [Finset.sup_insert]
      change closure (Union.union (V i : Set Y) ((s.sup V : Opens Y) : Set Y)) <= _
      rw [closure_union]
      exact Set.union_subset i.property ih
  refine Exists.elim (finite_open_carrier bot_le sub cover n w) fun s hs =>
    Exists.elim hs fun t ht => ?_
  have inside : closure (addPatches Bot.bot V s : Set Y) <= (W : Set Y) := by
    unfold addPatches
    rw [bot_sup_eq]
    exact bound s
  exact Exists.intro (addPatches Bot.bot V s)
    (And.intro isClosed_closure.isCompact (And.intro inside
      (Exists.intro (patches_le bot_le sub s) (Exists.intro t ht))))

variable (p : Nat) (hp : 0 < p) (B C R : PatchOpen X)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
/-- Shrink the chart to R first. The same compactly carried boundary
evaluates every transition term and dies in the smaller chart. -/
theorem compact_match (le : R <= C) (d : OpenGroup (2*p) (Max.max B R)) :
    Exists fun H : PatchOpen X =>
      IsCompact (closure (H : Set (ComplexPoint X))) /\
      closure (H : Set (ComplexPoint X)) <= ((Min.min B R : PatchOpen X) : Set (ComplexPoint X)) /\
      Exists fun i : H <= Min.min B R => Exists fun t : OpenGroup (2*p-1) H =>
        openHomologyMap (2*p-1) (i.trans inf_le_right) t = 0 /\
        matched p hp C B
          (openHomologyMap (2*p-1) (i.trans (inf_le_inf le_rfl le)) t)
          (openHomologyMap (2*p) (sup_le_sup le_rfl le) d) := by
  refine Exists.elim (match_from_union p hp R B d) fun w hw =>
    Exists.elim (inner_carrier X _ _ w) fun H h => Exists.elim h.2.2 fun i hi =>
    Exists.elim hi fun t ht => Exists.intro H (And.intro h.1 (And.intro h.2.1
      (Exists.intro i (Exists.intro t (And.intro ?_ ?_)))))
  next =>
    have die := matched_killed p hp R B hw
    rw [<- ht] at die
    exact (DFunLike.congr_fun (openHomologyMap_comp _ i inf_le_right) t).trans die
  next =>
    have enlarge := match_chart X p hp B C R le w d hw
    rw [<- ht] at enlarge
    rw [openHomologyMap_comp _ i (inf_le_inf le_rfl le), LinearMap.comp_apply]
    exact enlarge

end
end LegendreTensor.Hodge
