/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LinkBoundary

/-!
# Algebraic support by moving a link on the overlap
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (pos : 0 < p)
    (U V : Opens (TopCat.of (ComplexPoint X)))

/-- Approximation only on the overlap. Each coordinate can be shifted
independently in an infinite set. No depth condition on any level is input. -/
def linkApprox (g : LinkMap p U V) (r : ContinuousMap V (Fin p -> Complex)) : Prop :=
  (forall i, closedLevels X V (fun y => r y i)) /\
  Exists fun S : Fin p -> Set Complex => (forall i, (S i).Infinite) /\
    forall a : Fin p -> Complex, (forall i, Membership.mem (S i) (a i)) ->
      forall y : (Min.min V U : Opens (TopCat.of (ComplexPoint X))),
        Norm.norm (r (Subtype.mk y.val y.property.1) - a - (g y).val) < Norm.norm (g y).val

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
private theorem shift_link (g : LinkMap p U V) (r : ContinuousMap V (Fin p -> Complex))
    (a : Fin p -> Complex)
    (small : forall y : (Min.min V U : Opens (TopCat.of (ComplexPoint X))),
      Norm.norm (r (Subtype.mk y.val y.property.1) - a - (g y).val) < Norm.norm (g y).val) :
    Exists fun h : LinkMap p U V =>
      (forall y, (h y).val = r (Subtype.mk y.val y.property.1) - a) /\
      forall L, linkTest p U V g L = linkTest p U V h L := by
  let W := Min.min V U
  let j : W -> V := fun y => Subtype.mk y.val y.property.1
  have c : Continuous j := continuous_subtype_val.subtype_mk _
  have nz (y : W) : Not (r (j y) - a = 0) := by
    intro eq
    have b : Norm.norm (r (j y) - a - (g y).val) < Norm.norm (g y).val := small y
    rw [eq, zero_sub, norm_neg] at b
    exact (lt_irrefl _) b
  let h : LinkMap p U V := TopCat.ofHom (ContinuousMap.mk
    (fun y => Subtype.mk (r (j y) - a) (nz y))
    (((r.continuous.comp c).sub continuous_const).subtype_mk nz))
  exact Exists.intro h (And.intro (fun _ => rfl) (link_stable p U V g h small))

set_option maxHeartbeats 1200000 in
private theorem level_quiet (v : AmbientClass X (2*p))
    (h : LinkMap p U V) (r : ContinuousMap V (Fin p -> Complex))
    (a : Fin p -> Complex)
    (form : forall y, (h y).val = r (Subtype.mk y.val y.property.1) - a)
    (L : Module.Dual Rat (Homology Rat (LinkSpace p) (2*p-1)))
    (read : overlapReading p pos U V (onUnion X p U V v) (linkTest p U V h L))
    (Z : Closeds X.left)
    (cover : forall y : V, r y = a ->
      Membership.mem (Z : Set X.left) (Point.underlying (X := X) y.val))
    (W : Opens (TopCat.of (ComplexPoint X))) (inside : W <= Max.max V U)
    (out : W <= outside X Z) (x : PeriodDomain X p) (lift : representedIn (2*p) W Top.top x) :
    rationalPeriod X p v x = 0 := by
  let B := Min.min V (outside X Z)
  have bv : B <= V := inf_le_left
  have take : W <= Max.max B U := by
    intro y hy
    exact Or.elim (inside hy) (fun mem => Or.inl (And.intro mem (out hy))) Or.inr
  let j : B -> V := fun y => Subtype.mk y.val y.property.1
  have c : Continuous j := continuous_subtype_val.subtype_mk _
  have nz (y : B) : Not (r (j y) - a = 0) :=
    fun eq => y.property.2.2 (cover (j y) (sub_eq_zero.mp eq))
  let q : Quiver.Hom ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj B) (LinkSpace p) :=
    TopCat.ofHom (ContinuousMap.mk (fun y => Subtype.mk (r (j y) - a) (nz y))
      (((r.continuous.comp c).sub continuous_const).subtype_mk nz))
  refine Exists.elim lift fun i hi => Exists.elim hi fun d hd => ?_
  have van := link_vanish p pos U V _ h L read B W bv take q
    (TopCat.ext (fun y => Subtype.ext (form (Subtype.mk y.val
      (And.intro y.property.1.1 y.property.2))))) d
  let k := take.trans (sup_le_sup bv (le_refl U))
  let m : Max.max V U <= Top.top := le_top
  have eq : openHomologyMap (2*p) m (openHomologyMap (2*p) k d) = x :=
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) k m) d).symm.trans hd
  rw [<- eq]
  exact van

private theorem avoid_both (A Z : Closeds X.left) (deep : codimAtLeast X (p+1) A)
    (dz : codimAtLeast X p Z) (x : PeriodDomain X p)
    (avoid : representedIn (2*p) (outside X Z) Top.top x) :
    representedIn (2*p) (outside X (Max.max A Z)) Top.top x := by
  have base := (outside_homology_range X A (p+1) deep).1 (2*p) (by omega) x
  refine Exists.elim base fun u hu => ?_
  have hit : Membership.mem (outsideImage X p Z) (patchPush X p A u) := by
    change patchPush X p A u = x at hu
    rw [hu]
    exact avoid.choose_spec
  refine Exists.elim ((refine_iff_image X p A Z dz u).mpr hit) fun i hi =>
    Exists.elim hi fun w hw => Exists.intro le_top (Exists.intro w ?_)
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) w).trans
    ((congrArg (patchPush X p A) hw).trans hu)

set_option maxHeartbeats 1400000 in
/-- The level is selected from the approximating tuple. It supports
the original rational class for every observer at once. -/
theorem link_support (A : Closeds X.left) (deep : codimAtLeast X (p+1) A)
    (spans : outside X A <= Max.max V U)
    (g : LinkMap p U V) (L : Module.Dual Rat (Homology Rat (LinkSpace p) (2*p-1)))
    (r : ContinuousMap V (Fin p -> Complex)) (approx : linkApprox X p U V g r)
    (v : AmbientClass X (2*p))
    (read : overlapReading p pos U V (onUnion X p U V v) (linkTest p U V g L)) :
    Exists fun a : Fin p -> Complex => Exists fun Z : Closeds X.left =>
      codimAtLeast X p Z /\
      (forall y : V, r y = a ->
        Membership.mem (Z : Set X.left) (Point.underlying (X := X) y.val)) /\
      Exists fun c : SupportedClass X (analyticSupport X Z) (2*p) =>
        AlgebraicGeometry.ComplexPoint.forgetSupport Rat X (analyticSupport X Z) (2*p) c = v := by
  refine Exists.elim approx.2 fun S hs =>
    Exists.elim (select_levels X V p r approx.1 S hs.1) fun a ha =>
    Exists.elim ha.2 fun Z hz =>
    Exists.elim (shift_link X p U V g r a (hs.2 a ha.1)) fun h hh =>
      Exists.intro a (Exists.intro Z (And.intro hz.1 (And.intro hz.2 ?_)))
  rw [hh.2 L] at read
  apply (supported_iff_off_periods X p Z v).mpr
  intro x off
  have inc : outside X (Max.max A Z) <= Max.max V U :=
    fun _ hy => spans (And.intro trivial (fun bad => hy.2 (Or.inl bad)))
  have out : outside X (Max.max A Z) <= outside X Z :=
    fun _ hy => And.intro trivial (fun bad => hy.2 (Or.inr bad))
  exact level_quiet X p pos U V v h r a hh.1 L read Z hz.2 _ inc out x
    (avoid_both X p A Z deep hz.1 x off)

private theorem strict_link_bound {a b c d h : Nat}
    (ab : a + b = h) (cd : c + d = h) (lt : b < d) : c + 1 <= a := by omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
include pos in
private theorem detected_drop (v : hodgeClasses Rat X p)
    (alg : Membership.mem (algebraicCycleClassSpan X p) v.val)
    (x : PeriodDomain X p) (miss : unobserved X p x)
    (one : rationalPeriod X p v.val x = 1) :
    missingRank X p + 1 <= Module.finrank Rat (LinearMap.range (residualPeriods X p)) := by
  have dim := ambient_finite X p
  have van (w : hodgeClasses Rat X p)
      (hw : Membership.mem (LinearMap.ker (residualPeriods X p)) w)
      (z : PeriodDomain X p) (hz : unobserved X p z) : rationalPeriod X p w.val z = 0 := by
    let y : openResidual X p := Subtype.mk z (Submodule.subset_span hz)
    have he : residualPeriods X p w = 0 := LinearMap.mem_ker.mp hw
    change residualPeriods X p w y = 0
    rw [he]
    rfl
  have incl : LinearMap.ker (residualPeriods X p) <= LinearMap.ker (missingMap X p) := by
    intro w hw
    apply LinearMap.mem_ker.mpr
    change (algebraicCycleClassSpan X p).mkQ w.val = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact residual_zero_algebraic X p pos w.val (van w hw)
  have strict : LinearMap.ker (residualPeriods X p) < LinearMap.ker (missingMap X p) := by
    apply lt_of_le_not_ge incl
    intro back
    have hv : Membership.mem (LinearMap.ker (missingMap X p)) v :=
      LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr alg)
    exact one_ne_zero (one.symm.trans (van v (back hv) x miss))
  exact strict_link_bound (LinearMap.finrank_range_add_finrank_ker (residualPeriods X p))
    (LinearMap.finrank_range_add_finrank_ker (missingMap X p))
    (Submodule.finrank_lt_finrank_of_lt strict)

variable (e : Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int)))

def hasLink : Prop :=
  Exists fun A : Closeds X.left => codimAtLeast X (p+1) A /\
    Exists fun U : Opens (TopCat.of (ComplexPoint X)) =>
    Exists fun V : Opens (TopCat.of (ComplexPoint X)) =>
      outside X A <= Max.max V U /\
      Exists fun g : LinkMap p U V =>
      Exists fun L : Module.Dual Rat (Homology Rat (LinkSpace p) (2*p-1)) =>
        overlapReading p pos U V (onUnion X p U V (reducedBetti X p pos e))
          (linkTest p U V g L) /\
        Exists fun r : ContinuousMap V (Fin p -> Complex) => linkApprox X p U V g r

set_option maxHeartbeats 1700000 in
/-- A component of the constructed support repairs the given observer,
including when no map on any open gave a nonzero top pushforward. -/
theorem link_repair (data : hasLink X p pos e) (x : PeriodDomain X p)
    (miss : unobserved X p x) (one : rationalPeriod X p (reducedBetti X p pos e) x = 1) :
    Membership.mem (algebraicCycleClassSpan X p) (reducedBetti X p pos e) /\
    (Exists fun z : X.left => Exists fun h : Order.coheight z = p =>
      Not (componentPeriod X p z h x = 0) /\
      rationalPeriod X p (HSMul.hSMul (Inv.inv (componentPeriod X p z h x))
        (cycleComponentSheafClass X z h)) x = 1) /\
    scalarRepair X p x /\ patchSaving X p x /\
    missingRank X p + 1 <= Module.finrank Rat (LinearMap.range (residualPeriods X p)) := by
  let v := reducedBetti X p pos e
  refine Exists.elim data fun A ha => Exists.elim ha.2 fun U hu =>
    Exists.elim hu fun V hv => Exists.elim hv.2 fun g hg => Exists.elim hg fun L hl =>
    Exists.elim hl.2 fun r hr =>
    Exists.elim (link_support X p pos U V A ha.1 hv.1 g L r hr v hl.1) fun _ hs =>
    Exists.elim hs fun Z hz => ?_
  have alg := algebraic_of_closed_support X p v (Exists.intro Z (And.intro hz.1 hz.2.2))
  have no : Not (representedIn (2*p) (outside X Z) Top.top x) :=
    fun out => one_ne_zero (one.symm.trans ((supported_iff_off_periods X p Z v).mp hz.2.2 x out))
  refine Exists.elim (detect_inside X p Z hz.1 x no) fun z h =>
    Exists.elim h.2 fun k hit => ?_
  have pay := price_component X p x z k hit
  have good := (reduced_image X p pos v).mp (Exists.intro e rfl)
  exact And.intro alg (And.intro (Exists.intro z (Exists.intro k (And.intro hit pay.1)))
    (And.intro pay.2 (And.intro (scalarRepair.saving X p x pay.2)
      (detected_drop X p pos (Subtype.mk v good) alg x miss one))))

theorem hodge_of_links (supply :
    forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
      (q : Nat) (hp : 0 < q), q < dim Y.left ->
      forall (d : Hypercohomology Y (reducedForms Y q) ((2*q : Nat) - (1 : Int)))
        (x : PeriodDomain Y q), unobserved Y q x ->
        rationalPeriod Y q (reducedBetti Y q hp d) x = 1 -> hasLink Y q hp d) :
    HodgeConjecture := by
  apply hodge_iff_unobserved.mpr
  intro Y _ _ _ q hp inside d x miss one
  exact (link_repair Y q hp d (supply Y q hp inside d x miss one) x miss one).2.2.2.1

end
end LegendreTensor.Hodge
