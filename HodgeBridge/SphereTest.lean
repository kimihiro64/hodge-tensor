/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TubeSlice

/-!
# One sphere suffices to compare the normal measurements
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase)
    (p : Nat) (hp : 0 < p)
    (U V : Opens (TopCat.of (ComplexPoint X))) (t q : ContinuousMap V (ProbeSpace p))

/-- The tuple stays away from zero on the overlap. Approximation to
the normal coordinate is imposed on the image of one sphere only. -/
def sphereFit (eps : Real) : Prop :=
  0 < eps /\ (forall y, eps <= Norm.norm (overlapTuple X p V q U y)) /\
  Exists fun B : TopCat.{0} => PathConnectedSpace B /\ hasPatchBasis B /\
  Exists fun a : ContinuousMap V B => Exists fun r : Real => 0 < r /\
  Exists fun wide : forall y, r < Norm.norm (overlapTuple X p V t U y) =>
  Exists fun back : ContinuousMap (Prod B (outerRegion p r))
    ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj (Min.min V U)) =>
    (forall y, back (a (Subtype.mk y.val y.property.1),
      Subtype.mk (overlapTuple X p V t U y) (wide y)) = y) /\
    Exists fun c : B => Exists fun R : Real => r < R /\
    forall z : outerRegion p r, Norm.norm z.val = R ->
      let y := back (c,z)
      Norm.norm (overlapTuple X p V q U y - overlapTuple X p V t U y) + eps <=
        Norm.norm (overlapTuple X p V t U y)

variable (eps : Real)

theorem sphereFit.of_slack (tube : normalTube X p U V t)
    (slack : normalSlack X p U V t q eps) : sphereFit X p U V t q eps := by
  refine And.intro slack.1 (And.intro ?_ ?_)
  next =>
    intro y
    let w := overlapTuple X p V q U y
    let v := overlapTuple X p V t U y
    have le : Norm.norm v <= Norm.norm (w - v) + Norm.norm w := by
      have a := norm_sub_le w (w - v)
      rw [sub_sub_cancel, add_comm] at a
      exact a
    exact le_of_add_le_add_left ((slack.2 y).trans le)
  refine Exists.elim tube fun B hb => Exists.elim hb.2.2 fun a ha =>
    Exists.elim ha fun r hr => Exists.elim hr.2 fun wide hw => Exists.elim hw fun back eq => ?_
  have path : PathConnectedSpace B := hb.1
  let c : B := Classical.choice inferInstance
  exact Exists.intro B (And.intro hb.1 (And.intro hb.2.1 (Exists.intro a (Exists.intro r
    (And.intro hr.1 (Exists.intro wide (Exists.intro back (And.intro eq
      (Exists.intro c (Exists.intro (r+1) (And.intro (lt_add_one r)
        (fun z _ => slack.2 (back (c,z))))))))))))))

theorem sphereFit.tube (fit : sphereFit X p U V t q eps) : normalTube X p U V t := by
  refine Exists.elim fit.2.2 fun B hb => Exists.elim hb.2.2 fun a ha =>
    Exists.elim ha fun r hr => Exists.elim hr.2 fun wide hw => Exists.elim hw fun back h => ?_
  exact Exists.intro B (And.intro hb.1 (And.intro hb.2.1 (Exists.intro a (Exists.intro r
    (And.intro hr.1 (Exists.intro wide (Exists.intro back h.1)))))))

theorem sphereFit.gap (fit : sphereFit X p U V t q eps) :
    forall a, Membership.mem ({0} : Set (ProbeSpace p)) a ->
      Not (Membership.mem (closure (Set.range (overlapTuple X p V q U))) a) := by
  have bound : closure (Set.range (overlapTuple X p V q U)) <=
      {w | eps <= Norm.norm w} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro z hz
    refine Exists.elim hz fun y hy => ?_
    rw [<- hy]
    exact fit.2.1 y
  intro z hz cl
  have eq : z = 0 := hz
  have bad : eps <= Norm.norm z := bound cl
  rw [eq, norm_zero] at bad
  exact (not_le_of_gt fit.1) bad

local macro "sphereExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2081")

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 4500 in
private theorem move_match (fit : sphereFit X p U V t q eps)
    (b : OpenGroup (2*p-1) (Min.min V U)) (d : OpenGroup (2*p) (Max.max V U))
    (matchB : matched p hp U V b d) :
    let T := (Opens.toTopCat (TopCat.of (ComplexPoint X))).obj (Min.min V U)
    Exists fun m : Quiver.Hom T T => homologyMap Rat (2*p-1) m b = b /\
      forall y, Norm.norm (overlapTuple X p V q U (m y) - overlapTuple X p V t U (m y)) +
        eps <= Norm.norm (overlapTuple X p V t U (m y)) := by
  refine Exists.elim fit.2.2 fun B hb => Exists.elim hb.2.2 fun a ha =>
    Exists.elim ha fun r hr => Exists.elim hr.2 fun wide hw => Exists.elim hw fun back h =>
    Exists.elim h.2 fun c hc => Exists.elim hc fun R hR => ?_
  have path : PathConnectedSpace B := hb.1
  let Y := TopCat.of (ComplexPoint X)
  let j := (Opens.toTopCat Y).map (homOfLE (show Min.min V U <= V from inf_le_left))
  have killed : homologyMap Rat (2*p-1) j b = 0 := by
    refine Exists.elim matchB fun w hw => ?_
    rw [<- hw.1]
    let P := cutPair V U
    have ex := sphereExact (relativeChainShortComplex_shortExact Rat P) (2*p) (2*p-1)
      (by change 2*p-1+1 = 2*p; omega)
    have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex
    exact (he _).mpr (Exists.intro w rfl)
  have zero : homologyMap Rat (2*p-1) (TopCat.ofHom (a.comp j.hom)) b = 0 :=
    (DFunLike.congr_fun (homologyMap_comp Rat (2*p-1) j (TopCat.ofHom a)) b).trans
      ((congrArg (homologyMap Rat (2*p-1) (TopCat.ofHom a)) killed).trans (map_zero _))
  refine Exists.elim (move_to_sphere p hp B r R (a.comp j.hom) (overlapTuple X p V t U)
    wide back hb.2.1 h.1 c b zero hr.1 hR.1) fun m hm =>
    Exists.intro m (And.intro hm.1 ?_)
  intro y
  refine Exists.elim (hm.2 y) fun z hz => ?_
  rw [hz.2]
  exact hR.2 z hz.1

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 4500 in
/-- Every small shift detects every nonzero matched boundary. -/
theorem sphere_detects (fit : sphereFit X p U V t q eps) (a : ProbeSpace p)
    (small : Norm.norm a < eps)
    (safe : forall y, Not (overlapTuple X p V q U y = a))
    (b : OpenGroup (2*p-1) (Min.min V U)) (d : OpenGroup (2*p) (Max.max V U))
    (mb : matched p hp U V b d)
    (zero : homologyMap Rat (2*p-1) (exteriorMap (overlapTuple X p V q U) {a} safe) b = 0) :
    b = 0 := by
  refine Exists.elim (move_match X p hp U V t q eps fit b d mb) fun m hm => ?_
  have tube := sphereFit.tube X p U V t q eps fit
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
  apply tube_boundary X p U V t hp tube b d mb
  change homologyMap Rat (2*p-1) g b = 0
  have near (y) : Norm.norm ((h (m y)).val - (g (m y)).val) < Norm.norm (g (m y)).val := by
    change Norm.norm (q0 (m y) - a - t0 (m y)) < Norm.norm (t0 (m y))
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans_lt
      ((add_lt_add_of_le_of_lt le_rfl small).trans_le (hm.2 y))
  have same (w : LinkMap p U V) :
      homologyMap Rat (2*p-1) (CategoryStruct.comp m w) b = homologyMap Rat (2*p-1) w b := by
    rw [homologyMap_comp, LinearMap.comp_apply, hm.1]
  apply (Module.forall_dual_apply_eq_zero_iff Rat _).mp
  intro L
  have eq := DFunLike.congr_fun (link_stable p U V (CategoryStruct.comp m g)
    (CategoryStruct.comp m h) near L) b
  exact (congrArg L (same g).symm).trans
    (eq.trans ((congrArg L ((same h).trans kill)).trans (map_zero L)))

end
end LegendreTensor.Hodge
