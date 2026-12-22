/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CarrierCut

/-!
# Exact local prices for arbitrary families of regular sections
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (A : Closeds X.left) (z : X.left)

variable (U : Opens (TopCat.of (ComplexPoint X))) (maximal : maximalQuiet X p v A z U)
    (x : ComplexPoint X) (full : fullGerm X A z U x)
    (O : X.left.Opens) (V : Opens (TopCat.of (ComplexPoint X)))
    (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)
    (hx : Membership.mem V x) (N : Opens (TopCat.of (ComplexPoint X)))
    (hn : Membership.mem N x) {n : Nat} (s : Fin n -> LocalSection X O)

/-- The reference prices use the whole stratum on V. Only the
exception inside the smaller neighborhood N needs to be encoded. -/
def stratumRows : Set V := {y | Membership.mem (cycleComponentSupport X z) y.val}

def localRows : Set V :=
  {y | Membership.mem (exceptionSet X A U) y.val /\ Membership.mem N y.val}

set_option maxHeartbeats 1800000 in
include maximal full inside hx hn in
theorem local_span :
    rowSpan X O V s (localRows X A U V N) = rowSpan X O V s (stratumRows X z V) := by
  let S := localRows X A U V N
  let T := stratumRows X z V
  have sub : S <= T := fun y hy => exception_inside X p v A z U maximal y.val hy.1
  have le : rowSpan X O V s S <= rowSpan X O V s T :=
    Submodule.span_mono (Set.image_mono sub)
  refine Submodule.eq_of_le_of_finrank_le le (le_of_not_gt ?_)
  intro less
  refine Exists.elim (row_equation X O V inside s S T sub less) fun f hf =>
    Exists.elim (section_levels X O V inside f 0) fun C hc => ?_
  have avoid : Not (Membership.mem (C : Set X.left) z) := by
    intro h
    have all : pointClosed X z <= C := closure_minimal (Set.singleton_subset_iff.mpr h) C.isClosed
    exact Exists.elim hf.2 fun a ha => ha.2 ((hc a).mp (all ha.1))
  refine Exists.elim (full (Min.min V N) (And.intro hx hn) C avoid) fun y hy => ?_
  let a : V := Subtype.mk y hy.1.1
  exact hy.2.2 ((hc a).mpr (hf.1 a (And.intro hy.2.1 hy.1.2)))

set_option maxHeartbeats 1600000 in
include maximal full inside hx hn in
/-- At one common point every neighborhood must pay the full
complex span price for every finite family, even a family chosen
after the point and the neighborhood have been specified. -/
theorem local_price :
    let R := Module.finrank Complex (rowSpan X O V s (stratumRows X z V))
    rowCode X O V s (localRows X A U V N) R /\
      forall m, rowCode X O V s (localRows X A U V N) m -> R <= m := by
  have eq := local_span X p v A z U maximal x full O V inside hx N hn s
  have hit := row_attained X O V s (localRows X A U V N)
  rw [eq] at hit
  refine And.intro hit ?_
  intro m code
  have bound := row_price X O V s _ m code
  rw [eq] at bound
  exact bound

end
end LegendreTensor.Hodge
