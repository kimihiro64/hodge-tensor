/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FilteredLocus

/-!
# Two analytic loci determined before taking any algebraic closure
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (s : FilteredSource X p)
    (U : Opens (TopCat.of (ComplexPoint X))) (A : Closeds X.left)
    (y : ComplexPoint X) (e : ReducedInput X p) (r : FromReduced X p hp)
    (a : LowerInput X p hp U)

/-- Failure of the joint lower correction on every neighborhood. -/
def lowerFailure : Set (ComplexPoint X) :=
  {x | Membership.mem (outside X A) x /\
    forall W : Opens (TopCat.of (ComplexPoint X)), Membership.mem W x ->
      Not (clearsSides X p U W (onFiltered X p (Max.max U W) s))}

/-- This locus does not even use a filtered representative of the input. -/
def residueLocus : Set (ComplexPoint X) :=
  {x | Membership.mem (outside X A) x /\ filteredGerm X p U x}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
theorem lower_test (hr : relatesBoundary X p hp r)
    (ha : isPrimitive X p hp U e a)
    (image : filteredToDeRhamCohomology X p (2*p : Nat) s =
      fieldToDeRhamCohomologyLinear Rat X (2*p) (reducedBetti X p hp e))
    (hy : Membership.mem (outside X A) y) :
    Membership.mem (lowerFailure X p s U A) y <->
      Not (relativeNear X p U y (fromPrimitive X p hp U e r)) := by
  constructor
  next =>
    intro fail rel
    refine Exists.elim rel fun W hw =>
      Exists.elim (correction_of_relative X p hp U W e r a hr ha hw.2) fun b hb =>
      Exists.elim (zero_primitive_near X Top.top y p hp e trivial) fun V hv =>
      Exists.elim (compare_primitives X p hp U V e a 0 ha hv.2.2) fun q hq =>
      fail.2 (Min.min V W) (And.intro hv.1 hw.1) ?_
    exact (match_iff_clears X p hp U V (Min.min V W) e a q ha hv.2.2 hq inf_le_left s image).mp
      (Exists.intro _ (hb V q hq _ inf_le_left inf_le_right))
  next =>
    intro no
    exact And.intro hy (fun W h clear =>
      no (relative_of_filtered_clear X p hp U W y e r hr s h image clear))

variable (v : hodgeClasses Rat X p) (t : FilteredSource X p)
    (z : X.left)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5700 in
include hp in
/-- On a maximal quiet open the two tests account for exactly the
exceptional points. One filtered witness survives all smaller patches. -/
theorem transition_loci (pair : filteredPair X p v s t)
    (maximal : maximalQuiet X p v.val A z U) :
    exceptionSet X A U = Max.max (lowerFailure X p s U A) (residueLocus X p U A) := by
  refine Exists.elim ((reduced_image X p hp v.val).mpr v.property) fun d hd =>
    Exists.elim (boundary_comparison X p hp) fun b hb =>
    Exists.elim (control_germ X p hp v s t U d pair maximal.2.2.1 hd b hb).1 fun c hc => ?_
  have eq := pair.1
  rw [<- hd] at eq
  ext x
  constructor
  next =>
    intro mem
    by_cases rel : relativeNear X p U x (fromPrimitive X p hp U d b)
    case neg =>
      exact Or.inl ((lower_test X p hp s U A x d b c hb hc eq mem.1).mpr rel)
    refine Or.inr (And.intro mem.1 ?_)
    refine Exists.elim rel fun W hw =>
      Exists.elim (correction_of_relative X p hp U W d b c hb hc hw.2) fun f hf =>
      Exists.elim (zero_primitive_near X Top.top x p hp d trivial) fun V hv =>
      Exists.elim (compare_primitives X p hp U V d c 0 hc hv.2.2) fun q hq => ?_
    let N := Min.min V (Min.min W (outside X A))
    refine filteredGerm_of_match X p hp U V N x q f inf_le_left
      (And.intro hv.1 (And.intro hw.1 mem.1))
      (fun J k j => hf V q hq J k (j.trans (inf_le_right.trans inf_le_left))) ?_
    intro J hj j k split
    refine Exists.elim split fun l hl => ?_
    have quiet := split_quiet X p hp U V d c 0 q hq k (Exists.intro l hl.symm)
    rw [hd] at quiet
    have sub : J <= outside X A := j.trans (inf_le_right.trans inf_le_right)
    exact mem.2 (maximal.2.2.2 _ le_sup_right (sup_le sub maximal.2.1) quiet (Or.inl hj))
  next =>
    intro mem
    refine Or.elim mem (fun fail => And.intro fail.1 ?_)
      (fun obs => And.intro obs.1 (filteredGerm.outside X p U x obs.2))
    intro h
    exact (lower_test X p hp s U A x d b c hb hc eq fail.1).mp fail
      (relative_inside X p hp U x d b hb c hc h)

end
end LegendreTensor.Hodge
