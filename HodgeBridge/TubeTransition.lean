/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TubeBoundary

/-!
# One proper algebraic level for a whole analytic transition
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

section Split

variable {Y : TopCat.{0}} (p : Nat) (hp : 0 < p) (U V : Opens Y)

/-- The two restrictions vanish separately. The union reading may
be nonzero, even if neither patch is contractible. -/
def transitionOnly (F : Module.Dual Rat (OpenGroup (2*p) (Max.max V U))) : Prop :=
  (forall x, F (openHomologyMap (2*p) (show U <= Max.max V U from le_sup_right) x) = 0) /\
  (forall x, F (openHomologyMap (2*p) (show V <= Max.max V U from le_sup_left) x) = 0)

set_option maxHeartbeats 1200000 in
theorem transitionOnly.zero (F : Module.Dual Rat (OpenGroup (2*p) (Max.max V U)))
    (quiet : transitionOnly p U V F) (d : OpenGroup (2*p) (Max.max V U))
    (m : matched p hp U V 0 d) : F d = 0 := by
  let i : U <= Max.max V U := le_sup_right
  let j : V <= Max.max V U := le_sup_left
  let P := nestedPair i
  let f := cutMap i j
  let L := (relativeHomologyProjection Rat P (2*p)).hom
  refine Exists.elim m fun a ha =>
    Exists.elim ((lowerBoundary_zero_iff (cutPair V U) p hp a).mp ha.1) fun t ht => ?_
  have eq : L (openHomologyMap (2*p) j t) = L d :=
    (project_relative_map f (2*p) t).symm.trans
      ((congrArg (relativeHomologyMap Rat (2*p) f) ht).trans ha.2)
  have kill : L (d - openHomologyMap (2*p) j t) = 0 := by
    erw [map_sub, eq, sub_self]
  refine Exists.elim ((relativeProjection_eq_zero_iff P _ _).mp kill) fun u hu => ?_
  have sub : openHomologyMap (2*p) i u = d - openHomologyMap (2*p) j t := hu
  have val := quiet.1 u
  rw [sub, map_sub, quiet.2 t, sub_zero] at val
  exact val

end Split

variable (X : CycleBase) (p : Nat) (hp : 0 < p)
    (U V : Opens (TopCat.of (ComplexPoint X))) (t q : ContinuousMap V (ProbeSpace p))

set_option maxHeartbeats 1200000 in
/-- Construct the left inverse from a trivialization on V. The base
can require many contractible charts. -/
theorem product_tube (B : TopCat.{0}) [PathConnectedSpace B] (basis : hasPatchBasis B)
    (e : Homeomorph V (Prod B (ProbeSpace p)))
    (normal : forall y, t y = (e y).2)
    (r : Real) (hr : 0 < r)
    (collar : forall y : V, Membership.mem U y.val <-> r < Norm.norm (t y)) :
    normalTube X p U V t := by
  let a : ContinuousMap V B := ContinuousMap.mk (fun y => (e y).1)
    (continuous_fst.comp e.continuous)
  have wide (y) : r < Norm.norm (overlapTuple X p V t U y) :=
    (collar (Subtype.mk y.val y.property.1)).mp y.property.2
  let g : Prod B (outerRegion p r) -> V := fun z => e.symm (z.1, z.2.val)
  have cg : Continuous g := e.symm.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have good (z) : Membership.mem (Min.min V U) (g z).val := by
    refine And.intro (g z).property ((collar (g z)).mpr ?_)
    rw [normal]
    unfold g
    rw [e.apply_symm_apply]
    exact z.2.property
  refine Exists.intro B (And.intro inferInstance (And.intro basis (Exists.intro a
    (Exists.intro r (And.intro hr (Exists.intro wide ?_))))))
  refine Exists.intro (ContinuousMap.mk (fun z => Subtype.mk (g z).val (good z))
    ((continuous_subtype_val.comp cg).subtype_mk _)) ?_
  intro y
  let z : V := Subtype.mk y.val y.property.1
  apply Subtype.ext
  change (e.symm ((e z).1, t z)).val = y.val
  rw [normal, Prod.mk.eta, e.symm_apply_apply]

/-- The approximation is needed only on the overlap. Reserve a
positive absolute slack to choose one shift after approximation. -/
def normalSlack (eps : Real) : Prop :=
  0 < eps /\ forall y, Norm.norm (overlapTuple X p V q U y - overlapTuple X p V t U y) +
    eps <= Norm.norm (overlapTuple X p V t U y)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private theorem shifted_detects (tube : normalTube X p U V t)
    (a : ProbeSpace p)
    (near : forall y, Norm.norm ((overlapTuple X p V q U y - a) - overlapTuple X p V t U y) <
      Norm.norm (overlapTuple X p V t U y))
    (safe : forall y, Not (overlapTuple X p V q U y = a))
    (b : OpenGroup (2*p-1) (Min.min V U)) (d : OpenGroup (2*p) (Max.max V U))
    (m : matched p hp U V b d)
    (zero : homologyMap Rat (2*p-1) (exteriorMap (overlapTuple X p V q U) {a} safe) b = 0) :
    b = 0 := by
  let q0 := overlapTuple X p V q U
  let t0 := overlapTuple X p V t U
  let g : LinkMap p U V := exteriorMap t0 {0}
    (fun y h => tube_gap X p U V t tube _ h (subset_closure (Set.mem_range_self y)))
  let f := exteriorMap q0 {a} safe
  let N := TopCat.of (Set.compl ({a} : Set (ProbeSpace p)))
  have off (z : N) : Not (z.val - a = 0) := sub_ne_zero.mpr z.property
  let j : Quiver.Hom N (LinkSpace p) :=
    TopCat.ofHom (ContinuousMap.mk (fun z => Subtype.mk (z.val - a) (off z))
      ((continuous_subtype_val.sub continuous_const).subtype_mk off))
  let h := CategoryStruct.comp f j
  have kill : homologyMap Rat (2*p-1) h b = 0 :=
    (DFunLike.congr_fun (homologyMap_comp Rat (2*p-1) f j) b).trans
      ((congrArg (homologyMap Rat (2*p-1) j) zero).trans (map_zero _))
  apply tube_boundary X p U V t hp tube b d m
  change homologyMap Rat (2*p-1) g b = 0
  apply (Module.forall_dual_apply_eq_zero_iff Rat _).mp
  intro L
  have eq := DFunLike.congr_fun (link_stable p U V g h near L) b
  exact eq.trans ((congrArg L kill).trans (map_zero L))

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
include hp in
/-- The shift and its Zariski closure are chosen once, before the
union class or the transition functional. Every class avoiding that
level has zero overlap boundary. -/
theorem tube_level (D : Closeds X.left) (depth : codimAtLeast X 1 D)
    (reach : outside X D <= Max.max V U) (tube : normalTube X p U V t)
    (reg : fromSections X V p q) (eps : Real) (slack : normalSlack X p U V t q eps) :
    Exists fun a : ProbeSpace p =>
      let Z := levelClosure X p V q a
      Norm.norm a < eps /\ codimAtLeast X p Z /\ codimAtLeast X (p+1) (Min.min D Z) /\
      forall b d, matched p hp U V b d ->
        Membership.mem (outsideImage X p Z)
          (openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top) d) -> b = 0 := by
  refine Exists.elim (dense_proper_levels X V p q D depth (sectionTuple_levels X V p q reg)
    0 eps slack.1) fun a ha => ?_
  have small : Norm.norm a < eps := by
    simpa only [Metric.mem_ball, dist_zero_right] using ha.2
  let w := overlapTuple X p V q U
  let u := overlapTuple X p V t U
  have near (y) : Norm.norm (w y - a - u y) < Norm.norm (u y) := by
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans_lt
      ((add_lt_add_of_le_of_lt le_rfl small).trans_le (slack.2 y))
  have safe (y) : Not (w y = a) := by
    intro eq
    have bad := near y
    rw [eq, sub_self, zero_sub, norm_neg] at bad
    exact (lt_irrefl _) bad
  refine Exists.intro a (And.intro small (And.intro ha.1.1 (And.intro ha.1.2 ?_)))
  intro b d m off
  exact shifted_detects X p hp U V t q tube a near safe b d m
    (puncture_zero X p hp U V q b d m D reach a safe ha.1.2 (Exists.intro le_top off))

end
end LegendreTensor.Hodge
