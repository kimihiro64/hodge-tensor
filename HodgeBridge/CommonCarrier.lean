/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import OverlapProjection

/-!
# A common compact carrier for all the persistent directions
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (A : Closeds X.left) (z : X.left) (U V : PatchOpen X)
    (W H0 : PatchOpen X)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5200 in
omit [IsIntegral X.left] [Smooth X.hom] in
private theorem family_carrier (inside : closure (H0 : Set (ComplexPoint X)) <=
      (W : Set (ComplexPoint X))) (n : Nat) {I : Type} (v : I -> OpenGroup n W) (s : Finset I) :
    Exists fun H : PatchOpen X => H0 <= H /\
      closure (H : Set (ComplexPoint X)) <= (W : Set (ComplexPoint X)) /\
      Exists fun i : H <= W => forall j, Membership.mem s j ->
        Exists fun w => openHomologyMap n i w = v j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have sub : H0 <= W := Set.Subset.trans subset_closure inside
    exact Exists.intro H0 (And.intro le_rfl (And.intro inside
      (Exists.intro sub (fun j hj => False.elim (Finset.notMem_empty j hj)))))
  | @insert j s _ ih =>
    refine Exists.elim ih fun B hb => Exists.elim hb.2.2 fun b old =>
      Exists.elim (inner_carrier X W n (v j)) fun C hc =>
      Exists.elim hc.2.2 fun c new => ?_
    have sub : Max.max B C <= W := sup_le b c
    refine Exists.intro (Max.max B C) (And.intro (hb.1.trans le_sup_left)
      (And.intro ?_ (Exists.intro sub ?_)))
    next =>
      change closure (Union.union (B : Set (ComplexPoint X)) (C : Set (ComplexPoint X))) <= _
      rw [closure_union]
      exact Set.union_subset hb.2.1 hc.2.1
    next =>
      intro k hk
      refine Or.elim (Finset.mem_insert.mp hk) (fun eq => ?_) (fun mem => ?_)
      next =>
        refine Exists.elim new fun t ht =>
          Exists.intro (openHomologyMap n (show C <= Max.max B C from le_sup_right) t) ?_
        exact (DFunLike.congr_fun (openHomologyMap_comp n le_sup_right sub) t).symm.trans
          (ht.trans (congrArg v eq.symm))
      next =>
        refine Exists.elim (old k mem) fun t ht =>
          Exists.intro (openHomologyMap n (show B <= Max.max B C from le_sup_left) t) ?_
        exact (DFunLike.congr_fun (openHomologyMap_comp n le_sup_left sub) t).symm.trans ht

abbrev directionLift (n : Nat) (H : PatchOpen X) :=
  LinearMap (RingHom.id Rat) (persistentDirections X p A z U V) (OpenGroup n H)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5200 in
/-- Include the previously chosen open H0, so the original signed cycle
and every point of the new linear family can use the same decoder. -/
theorem common_carrier (inside : closure (H0 : Set (ComplexPoint X)) <=
      (W : Set (ComplexPoint X))) (n : Nat) (L : directionLift X p A z U V n W) :
    Exists fun H : PatchOpen X => H0 <= H /\
      IsCompact (closure (H : Set (ComplexPoint X))) /\
      closure (H : Set (ComplexPoint X)) <= (W : Set (ComplexPoint X)) /\
      Exists fun i : H <= W => Exists fun T : directionLift X p A z U V n H =>
        (openHomologyMap n i).comp T = L := by
  classical
  let Q := persistentDirections X p A z U V
  have fin : FiniteDimensional Rat Q := persistent_finite X p A z U V
  let b := Module.finBasis Rat Q
  refine Exists.elim (family_carrier X W H0 inside n (fun j => L (b j)) Finset.univ)
    fun H h => Exists.elim h.2.2 fun i hi => ?_
  let w := fun j => (hi j (Finset.mem_univ j)).choose
  refine Exists.intro H (And.intro h.1 (And.intro isClosed_closure.isCompact
    (And.intro h.2.1 (Exists.intro i (Exists.intro (b.constr Rat w) ?_)))))
  apply b.ext
  intro j
  rw [LinearMap.comp_apply, b.constr_basis]
  exact (hi j (Finset.mem_univ j)).choose_spec

end
end LegendreTensor.Hodge
