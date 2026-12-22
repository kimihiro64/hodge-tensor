/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ConiveauStep

/-!
# Removing the singular locus without losing a period
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

local macro "componentInclusion" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry "cycleComponent\u03b9")
local macro "componentRange" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry "range_cycleComponent\u03b9")

/-- The generic point is never in the image of the singular locus. -/
theorem generic_not_singular (z : X.left) :
    Not (Membership.mem (cycleComponentSingularAmbientClosedFiltration X z 0 : Set X.left) z) := by
  intro mem
  let S := cycleComponentSingularAmbientClosedFiltration X z 0
  let i := componentInclusion X.left z
  have sub : closure ({z} : Set X.left) <= (S : Set X.left) :=
    closure_minimal (Set.singleton_subset_iff.mpr mem) S.isClosed
  rw [<- componentRange X.left z] at sub
  refine Exists.elim (dense_cycleComponent_smoothLocus X z).nonempty fun y hy => ?_
  have h : Membership.mem (S : Set X.left) (i y) := sub (Exists.intro y rfl)
  refine Exists.elim h fun t ht => ?_
  have e : t = y := i.isClosedEmbedding.injective ht.2
  subst t
  exact ht.1 hy

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
private theorem strict_depth (q : Nat) (x y : X.left) (hx : (q : ENat) <= Order.coheight x)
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

theorem singular_depth (r : Nat) (z : X.left) (hz : Order.coheight z = r) :
    codimAtLeast X (r+1) (cycleComponentSingularAmbientClosedFiltration X z 0) := by
  intro y hy
  refine strict_depth X r z y hz.ge ?_ ?_
  next =>
    rw [<- componentRange X.left z]
    exact Exists.elim hy fun t ht => Exists.intro t ht.2
  next =>
    intro eq
    subst y
    exact generic_not_singular X z hy

variable (p r : Nat)

/-- Preserve the entire ambient image when adding any deeper exclusion. -/
def stableBelow (A : Closeds X.left) : Prop :=
  forall D, codimAtLeast X (r+1) D ->
    outsideImage X p A <= outsideImage X p (Max.max A D)

theorem stabilize_below (A : Closeds X.left) :
    Exists fun C => codimAtLeast X (r+1) C /\ stableBelow X p r (Max.max A C) := by
  classical
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let d (C) := Module.finrank Rat (outsideImage X p (Max.max A C))
  have possible : Exists fun n : Nat =>
      Exists fun C => codimAtLeast X (r+1) C /\ d C = n :=
    Exists.intro (d Bot.bot) (Exists.intro Bot.bot
      (And.intro (fun _ h => False.elim h) rfl))
  refine Exists.elim (Nat.find_spec possible) fun C hc => Exists.intro C (And.intro hc.1 ?_)
  intro D hd
  have min : d C <= d (Max.max C D) := by
    rw [hc.2]
    exact Nat.find_min' possible (Exists.intro (Max.max C D)
      (And.intro (depth_union X hc.1 hd) rfl))
  rw [sup_assoc]
  exact (Submodule.eq_of_le_of_finrank_le (outsideImage_anti X p
    (sup_le_sup (le_refl A) (show C <= Max.max C D from le_sup_left))) min).ge

variable (v : AmbientClass X (2*p))

/-- The support in the open consists of one smooth piece. -/
def cleanComponent (A : Closeds X.left) (z : X.left) : Prop :=
  codimAtLeast X r A /\ Order.coheight z = r /\ Not (Membership.mem (A : Set X.left) z) /\
  cycleComponentSingularAmbientClosedFiltration X z 0 <= A /\
  vanishesOff X p v (Max.max A (pointClosed X z))

set_option maxHeartbeats 1100000 in
/-- One open and one normalized period work for every deeper closed set. -/
theorem clean_obstruction (start : hasDepth X p v r) (stop : Not (hasDepth X p v (r+1))) :
    Exists fun A => stableBelow X p r A /\
      Exists fun z => cleanComponent X p r v A z /\
        Exists fun x => Membership.mem (outsideImage X p A) x /\ rationalPeriod X p v x = 1 := by
  refine Exists.elim (isolate_component X p v r start stop) fun B hb =>
    Exists.elim hb.2.2 fun z hz => ?_
  let S := cycleComponentSingularAmbientClosedFiltration X z 0
  refine Exists.elim (stabilize_below X p r (Max.max B S)) fun C hc => ?_
  let A := Max.max (Max.max B S) C
  have deep : codimAtLeast X (r+1) (Max.max S C) :=
    depth_union X (singular_depth X r z hz.1) hc.1
  have depth : codimAtLeast X r A := by
    unfold A
    rw [sup_assoc]
    exact depth_union X hb.1 (weaken_depth X (Nat.le_succ _) deep)
  have no : Not (vanishesOff X p v A) := by
    unfold A
    rw [sup_assoc]
    exact hb.2.1 _ deep
  have last : vanishesOff X p v (Max.max A (pointClosed X z)) := by
    have sub : B <= A := le_sup_left.trans le_sup_left
    exact fun x hx => hz.2 x (outsideImage_anti X p (sup_le_sup sub le_rfl) hx)
  have free : Not (Membership.mem (A : Set X.left) z) := by
    intro mem
    have le : pointClosed X z <= A :=
      closure_minimal (Set.singleton_subset_iff.mpr mem) A.isClosed
    rw [sup_eq_left.mpr le] at last
    exact no last
  refine Exists.intro A (And.intro hc.2 (Exists.intro z (And.intro (And.intro depth
    (And.intro hz.1 (And.intro free (And.intro (le_sup_right.trans le_sup_left) last)))) ?_)))
  have nz : Exists fun y => Membership.mem (outsideImage X p A) y /\
      Not (rationalPeriod X p v y = 0) := by
    by_contra! h
    exact no h
  refine Exists.elim nz fun y hy => ?_
  let a := Inv.inv (rationalPeriod X p v y)
  refine Exists.intro (HSMul.hSMul a y) (And.intro ((outsideImage X p A).smul_mem a hy.1) ?_)
  rw [map_smul, smul_eq_mul]
  exact (isUnit_iff_ne_zero.mpr hy.2).inv_mul_cancel

/-- The pair of opens before and after removing the chosen component. -/
abbrev stratumPair (A : Closeds X.left) (z : X.left) : TopPair.{0} :=
  openInclusionPair (TopCat.of (ComplexPoint X)) (homOfLE (outside_le X
    (show A <= Max.max A (pointClosed X z) from le_sup_left)))

/-- A relative class on the smooth piece recovering all ambient periods
on this open, without requiring a cycle to exist there. -/
def stratumReading (A : Closeds X.left) (z : X.left)
    (c : RelativeCohomology Rat (stratumPair X A z) (2*p)) : Prop :=
  forall u : PatchCycles X p A,
    relativeCohomologyEquivDualHomology Rat (stratumPair X A z) (2*p) c
      ((relativeHomologyProjection Rat (stratumPair X A z) (2*p)).hom u) =
      rationalPeriod X p v (patchPush X p A u)

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1600000 in
theorem read_stratum {A : Closeds X.left} {z : X.left}
    (h : cleanComponent X p r v A z) :
    Exists fun c => stratumReading X p v A z c := by
  let P := stratumPair X A z
  let f := (rationalPeriod X p v).comp (patchPush X p A)
  let g := (relativeHomologyProjection Rat P (2*p)).hom
  have mem : Membership.mem (LinearMap.range g.dualMap) f := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro u hu
    refine Exists.elim ((relativeProjection_eq_zero_iff P (2*p) u).mp hu) fun d hd => ?_
    have eq : refinePush X p (show A <= Max.max A (pointClosed X z) from le_sup_left) d = u := hd
    change rationalPeriod X p v (patchPush X p A u) = 0
    apply h.2.2.2.2
    exact Exists.intro d ((patchPush_refine X p le_sup_left d).symm.trans
      (congrArg (patchPush X p A) eq))
  refine Exists.elim mem fun a ha => ?_
  let e := relativeCohomologyEquivDualHomology Rat P (2*p)
  refine Exists.intro (e.symm a) ?_
  intro u
  change e (e.symm a) (g u) = f u
  rw [e.apply_symm_apply]
  exact DFunLike.congr_fun ha u

/-- Any observer seen on a stable open lifts off every codimension-p component. -/
theorem lifts_of_stableBelow (lt : r < p) {A : Closeds X.left}
    (stable : stableBelow X p r A) (x : PeriodDomain X p)
    (mem : Membership.mem (outsideImage X p A) x) : liftsEverywhere X p x := by
  intro y hy
  have hz := point_depth X (r+1) y ((ENat.natCast_le_natCast.mpr lt).trans hy.ge)
  have m : Membership.mem (outsideImage X p (pointClosed X y)) x :=
    outsideImage_anti X p le_sup_right (stable _ hz mem)
  exact m

/-- At the last step, every prescribed lift on the open survives
a further admissible exclusion, even in the kernel of the ambient map. -/
theorem penultimate_lift {A : Closeds X.left} (stable : stableBelow X p r A)
    (hp : r+1 = p) (D : Closeds X.left) (hd : codimAtLeast X (r+1) D)
    (u : PatchCycles X p A) :
    representedIn (2*p) (outside X (Max.max A D)) (outside X A) u := by
  apply (refine_iff_image X p A D (weaken_depth X hp.ge hd) u).mpr
  exact outsideImage_anti X p le_sup_right (stable D hd (Exists.intro u rfl))

end
end LegendreTensor.Hodge
