/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TransitionSaving

/-!
# Moving a Betti observer away from a product chart
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

section Radial
variable {B E : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup E] [NormedSpace Real E] [ProperSpace E]
    {X : TopCat.{0}} [T2Space X] [CompactSpace X]
    (e : OpenPartialHomeomorph (Prod B E) X) (full : e.source = Set.univ)
    (W : Opens X) (away : forall b, Not (Membership.mem W (e (b, 0))))

local macro "cancelRadius" : term =>
  return Lean.mkIdent (Lean.Name.str .anonymous "div_mul_cancel\u2080")

private def expand (r : Real) (t : unitInterval) (v : E) : E :=
  HSMul.hSMul (Max.max (1 : Real) (t.val * r / Norm.norm v)) v

omit [ProperSpace E] in
private theorem expand_zero (r : Real) (v : E) : expand r 0 v = v := by
  simp [expand]

omit [ProperSpace E] in
private theorem expand_one (r : Real) (v : E) (ne : Not (v = 0)) :
    r <= Norm.norm (expand r 1 v) := by
  have pos := norm_pos_iff.mpr ne
  change r <= Norm.norm (HSMul.hSMul (Max.max (1 : Real) (1*r / Norm.norm v)) v)
  rw [one_mul, norm_smul, Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
  have le := mul_le_mul_of_nonneg_right
    (le_max_right (1 : Real) (r / Norm.norm v)) pos.le
  rw [cancelRadius r pos.ne'] at le
  exact le

omit [ProperSpace E] in
private theorem expand_fixed (r : Real) (hr : 0 <= r) (t : unitInterval)
    (v : E) (h : r < Norm.norm v) : expand r t v = v := by
  have lt := hr.trans_lt h
  have le := (div_le_one lt).mpr ((mul_le_of_le_one_left hr t.property.2).trans h.le)
  unfold expand
  rw [max_eq_left le, one_smul]

open scoped Classical

/-- Radially move points inside the chart and leave the exterior fixed. -/
private def motion (r : Real) (w : Prod unitInterval W) : X :=
  if Membership.mem e.target w.2.val then
    e ((e.symm w.2.val).1, expand r w.1 (e.symm w.2.val).2)
  else w.2.val

omit [CompactSpace B] [NormedSpace Real E] [ProperSpace E] [T2Space X] [CompactSpace X] in
include away in
private theorem off_zero (w : W) (h : Membership.mem e.target w.val) :
    Not ((e.symm w.val).2 = 0) := by
  intro eq
  apply away (e.symm w.val).1
  rw [<- eq, Prod.mk.eta, e.right_inv h]
  exact w.property

omit [CompactSpace X] in
include full away in
private theorem motion_continuous (r : Real) (hr : 0 <= r) :
    Continuous (motion e W r) := by
  let x : Prod unitInterval W -> X := fun z => z.2.val
  have hx : Continuous x := continuous_subtype_val.comp continuous_snd
  have inS (q : Prod B E) : Membership.mem e.source q := by rw [full]; trivial
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : Membership.mem e.target (x z)
  next =>
    have hs := (e.continuousAt_symm h).comp (hx.continuousAt (x := z))
    have hn := norm_ne_zero_iff.mpr (off_zero e W away z.2 h)
    have ht : Continuous (fun a : Prod unitInterval W => a.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hg := (continuousAt_const (y := (1 : Real))).max
      (((ht.continuousAt (x := z)).mul (continuousAt_const (y := r))).div hs.snd.norm hn)
    let g := fun a : Prod unitInterval W =>
      ((e.symm (x a)).1, expand r a.1 (e.symm (x a)).2)
    have hcont : ContinuousAt g z := hs.fst.prodMk (hg.smul hs.snd)
    apply ((e.continuousAt (inS (g z))).comp hcont).congr
    apply Filter.Eventually.mono (hx.continuousAt.eventually_mem (e.open_target.mem_nhds h))
    intro a ha
    exact (ite_eq_left ha).symm
  next =>
    let C := Set.prod (Set.univ : Set B) (Metric.closedBall (0 : E) r)
    have co : IsCompact C := isCompact_univ.prod (isCompact_closedBall _ _)
    have cl := (co.image_of_continuousOn
      (e.continuousOn.mono (show C <= e.source from fun q _ => inS q))).isClosed
    have out : Not (Membership.mem (Set.image e C) (x z)) := by
      intro bad
      refine Exists.elim bad fun y hy => ?_
      apply h
      rw [<- hy.2]
      exact e.map_source (inS y)
    apply (hx.continuousAt (x := z)).congr
    apply Filter.Eventually.mono
      (hx.continuousAt.eventually_mem (cl.isOpen_compl.mem_nhds out))
    intro a ha
    by_cases ok : Membership.mem e.target (x a)
    next =>
      have big : r < Norm.norm (e.symm (x a)).2 := by
        apply lt_of_not_ge
        intro small
        apply ha
        refine Exists.intro (e.symm (x a)) (And.intro (And.intro trivial ?_) (e.right_inv ok))
        rw [Metric.mem_closedBall, dist_zero_right]
        exact small
      unfold motion
      rw [ite_eq_left ok, expand_fixed r hr _ _ big, Prod.mk.eta, e.right_inv ok]
    next => exact (ite_eq_right ok).symm

variable (U : Opens X) (cover : Set.compl (U : Set X) <= e.target)

include full away cover in
private theorem displace :
    Exists fun u : Quiver.Hom ((Opens.toTopCat X).obj W) ((Opens.toTopCat X).obj U) =>
      Nonempty (TopCat.Homotopy
        ((Opens.toTopCat X).map (homOfLE (show W <= Top.top from le_top)))
        (CategoryStruct.comp u
          ((Opens.toTopCat X).map (homOfLE (show U <= Top.top from le_top))))) := by
  let K := Set.compl (U : Set X)
  have compact : IsCompact K := U.isOpen.isClosed_compl.isCompact
  have bounded := (compact.image_of_continuousOn
    ((e.continuousOn_symm.mono cover).snd)).isBounded
  refine Exists.elim ((Metric.isBounded_iff_subset_ball (0 : E)).mp bounded) fun s hs => ?_
  let r := Max.max 0 s
  have hr : 0 <= r := le_max_left _ _
  have cont := motion_continuous e full W away r hr
  have start (a : W) : motion e W r (0, a) = a.val := by
    unfold motion
    split
    next h => rw [expand_zero, Prod.mk.eta, e.right_inv h]
    next => rfl
  have finish (a : W) : Membership.mem U (motion e W r (1, a)) := by
    by_contra h
    have hit := cover h
    have small : Norm.norm (e.symm (motion e W r (1, a))).2 < r := by
      apply lt_of_lt_of_le _ (show s <= r from le_max_right _ _)
      have := hs (Exists.intro _ (And.intro h rfl))
      rwa [Metric.mem_ball, dist_zero_right] at this
    by_cases ok : Membership.mem e.target a.val
    next =>
      have low := expand_one r _ (off_zero e W away a ok)
      unfold motion at small
      rw [ite_eq_left ok, e.left_inv (by rw [full]; trivial)] at small
      exact (not_lt_of_ge low) small
    next =>
      unfold motion at hit
      rw [ite_eq_right ok] at hit
      exact ok hit
  let u : Quiver.Hom ((Opens.toTopCat X).obj W) ((Opens.toTopCat X).obj U) :=
    TopCat.ofHom (ContinuousMap.mk (fun a : W => Subtype.mk _ (finish a))
      ((cont.comp (continuous_const.prodMk continuous_id)).subtype_mk finish))
  refine Exists.intro u (Nonempty.intro ?_)
  refine ContinuousMap.Homotopy.mk (ContinuousMap.mk
    (fun z => Subtype.mk (motion e W r z) trivial)
    (cont.subtype_mk (fun _ => trivial))) ?_ ?_
  next => intro a; exact Subtype.ext (start a)
  next => intro a; rfl

include full away cover in
/-- A cycle avoiding the center can be moved off the compact exception
within the same ambient homology class. The normal coordinates of the
exception may fill a ball. No condition on their cardinality is used. -/
theorem chart_move (n : Nat) (x : OpenGroup n (Top.top : Opens X))
    (hw : representedIn n W Top.top x) : representedIn n U Top.top x := by
  refine Exists.elim hw fun _ hy => Exists.elim hy fun y eq => ?_
  refine Exists.elim (displace e full W away U cover) fun u hu => ?_
  refine Exists.intro le_top (Exists.intro (homologyMap Rat n u y) ?_)
  let i := (Opens.toTopCat X).map (homOfLE (show W <= Top.top from le_top))
  let j := (Opens.toTopCat X).map (homOfLE (show U <= Top.top from le_top))
  have same : homologyMap Rat n i = homologyMap Rat n (CategoryStruct.comp u j) := by
    exact congrArg ModuleCat.Hom.hom
      (hu.some.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of Rat Rat) n)
  rw [homologyMap_comp] at same
  exact (DFunLike.congr_fun same y).symm.trans eq

end Radial

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {Y : CycleBase} [IsIntegral Y.left] [Smooth Y.hom]
    (f : Quiver.Hom X Y) [Flat f.left]

/-- The actual scheme fiber over an analytic point of the target. -/
def centralFiber (y : ComplexPoint Y) : Closeds X.left :=
  inverseSupport f (Closeds.mk {Point.underlying (X := Y) y} (underlying_closed y))

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
private theorem central_depth (y : ComplexPoint Y) :
    codimAtLeast X (dim Y.left) (centralFiber X f y) := by
  apply inverseSupport_codim
  intro z hz
  have eq : z = Point.underlying (X := Y) y := hz
  rw [eq]
  exact (SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
    (f := Y.hom) (d := dim Y.left) _ (underlying_closed y)).ge

variable {B E : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup E] [NormedSpace Real E] [ProperSpace E]
    (U V : Opens (TopCat.of (ComplexPoint X)))
    (chart : OpenPartialHomeomorph (Prod B E) (ComplexPoint X))
    (full : chart.source = Set.univ)
    (y : ComplexPoint Y)
    (center : forall b : B, Point.map f (chart (b, 0)) = y)
    (cover : Set.compl (U : Set (ComplexPoint X)) <= chart.target)

include full center cover in
omit [Flat f.left] [IsIntegral Y.left] [Smooth Y.hom] in
theorem displace_fiber (x : PeriodDomain X p)
    (off : representedIn (2*p) (outside X (centralFiber X f y)) Top.top x) :
    representedIn (2*p) U Top.top x := by
  apply chart_move chart full _ _ U cover _ _ off
  intro b bad
  apply bad.2
  change f.left (Point.underlying (X := X) (chart (b, 0))) = Point.underlying (X := Y) y
  exact (Point.underlying_map f (chart (b, 0))).symm.trans
    (congrArg (Point.underlying (X := Y)) (center b))

/-- The selected component lies in this particular fiber. It gives a
unit reading on the original observer and saves a full scalar rank. -/
def centralRepair (x : PeriodDomain X p) : Prop :=
  dim Y.left = p /\ codimAtLeast X p (centralFiber X f y) /\
  (Exists fun z : X.left => Membership.mem (centralFiber X f y : Set X.left) z /\
    Exists fun h : Order.coheight z = p =>
      Not (componentPeriod X p z h x = 0) /\
      rationalPeriod X p (HSMul.hSMul (Inv.inv (componentPeriod X p z h x))
        (cycleComponentSheafClass X z h)) x = 1) /\
  scalarRepair X p x /\ patchSaving X p x

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
include full center cover in
theorem repair_missed (large : p <= dim Y.left) (x : PeriodDomain X p)
    (missing : Not (representedIn (2*p) U Top.top x)) : centralRepair X p f y x := by
  let Z := centralFiber X f y
  have depth := central_depth X f y
  have d : codimAtLeast X p Z := fun z hz =>
    (ENat.natCast_le_natCast.mpr large).trans (depth z hz)
  have miss := mt (displace_fiber X p f U chart full y center cover x) missing
  refine Exists.elim (detect_inside X p Z d x miss) fun z hz =>
    Exists.elim hz.2 fun h hit => ?_
  have pay := price_component X p x z h hit
  have dimEq := le_antisymm (ENat.natCast_le_natCast.mp ((depth z hz.1).trans h.le)) large
  refine And.intro dimEq (And.intro d (And.intro ?_ (And.intro pay.2 ?_)))
  next => exact Exists.intro z (And.intro hz.1 (Exists.intro h (And.intro hit pay.1)))
  next => exact scalarRepair.saving X p x pay.2

include full center cover in
/-- The actual class comes from one closed fiber, even if the projected
exception is connected and has interior. Only the center of the chart
has to map to y. No chart compatibility is used away from the center. -/
theorem chart_support (pos : 0 < p) (large : p <= dim Y.left)
    (e : Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int)))
    (x : PeriodDomain X p) (one : rationalPeriod X p (reducedBetti X p pos e) x = 1)
    (b : Module.Dual Rat (OpenGroup (2*p-1) (Min.min V U)))
    (read : overlapReading p pos U V (onUnion X p U V (reducedBetti X p pos e)) b) :
    centralRepair X p f y x /\
      Exists fun c : SupportedClass X (analyticSupport X (centralFiber X f y)) (2*p) =>
        AlgebraicGeometry.ComplexPoint.forgetSupport Rat X
          (analyticSupport X (centralFiber X f y)) (2*p) c = reducedBetti X p pos e := by
  have zero := from_first_zero X p U V pos _ b read
  constructor
  next =>
    apply repair_missed X p f U chart full y center cover large x
    intro h
    exact one_ne_zero (one.symm.trans (zero x h))
  next =>
    apply (supported_iff_off_periods X p _ _).mpr
    intro w off
    exact zero w (displace_fiber X p f U chart full y center cover w off)

/-- Each exceptional point has a clopen neighborhood relative to the
exception contained in a chart. Different neighborhoods may have different
centers, and no finite list of charts is required. -/
def chartPieces (B E : Type) [TopologicalSpace B] [NormedAddCommGroup E] : Prop :=
  forall a : ComplexPoint X, Not (Membership.mem U a) ->
    Exists fun P : Opens (TopCat.of (ComplexPoint X)) =>
    Exists fun Q : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem P a /\
      (forall w : ComplexPoint X, Not (Membership.mem U w) ->
        (Membership.mem P w \/ Membership.mem Q w) /\
          Not (Membership.mem P w /\ Membership.mem Q w)) /\
      Exists fun c : OpenPartialHomeomorph (Prod B E) (ComplexPoint X) =>
        c.source = Set.univ /\
        (forall w : ComplexPoint X, Not (Membership.mem U w) ->
          Membership.mem P w -> Membership.mem c.target w) /\
        Exists fun t : ComplexPoint Y => forall b : B, Point.map f (c (b, 0)) = t

/-- A connected missed set needs just one of the available charts.
The resulting component recovers the chosen reading. -/
theorem pieces_save (large : p <= dim Y.left) (pieces : chartPieces X f U B E)
    (x : PeriodDomain X p) (miss : Not (representedIn (2*p) U Top.top x)) :
    Exists fun t : ComplexPoint Y => centralRepair X p f t x := by
  refine Exists.elim (connected_defect (2*p) x U miss) fun W hw => ?_
  have hit : Exists fun a : ComplexPoint X => Not (Membership.mem W a) := by
    by_contra! none
    have eq : W = Top.top := top_unique fun z _ => none z
    apply hw.2.1
    rw [eq]
    exact representedIn_self _ _ _
  have small : forall w : ComplexPoint X, Not (Membership.mem W w) ->
      Not (Membership.mem U w) := fun _ h u => h (hw.1 u)
  refine Exists.elim hit fun a ha => ?_
  refine Exists.elim (pieces a (small a ha)) fun P hp => Exists.elim hp fun Q hq => ?_
  refine Exists.elim hq.2.2 fun c hc => Exists.elim hc.2.2 fun t ht =>
    Exists.intro t ?_
  apply repair_missed X p f W c hc.1 t ht _ large x hw.2.1
  intro w h
  apply hc.2.1 w (small w h)
  refine Or.resolve_right (hq.2.1 w (small w h)).1 ?_
  intro q
  have meet := hw.2.2 _ _ P.isOpen Q.isOpen
    (fun z hz => (hq.2.1 z (small z hz)).1)
    (Exists.intro a (And.intro ha hq.1)) (Exists.intro w (And.intro h q))
  exact Exists.elim meet fun u hu => (hq.2.1 u (small u hu.1)).2 hu.2

theorem chart_transition_saving (pos : 0 < p) (large : p <= dim Y.left)
    (pieces : chartPieces X f U B E)
    (e : Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int)))
    (x : PeriodDomain X p) (one : rationalPeriod X p (reducedBetti X p pos e) x = 1)
    (b : Module.Dual Rat (OpenGroup (2*p-1) (Min.min V U)))
    (read : overlapReading p pos U V (onUnion X p U V (reducedBetti X p pos e)) b) :
    Exists fun t : ComplexPoint Y => centralRepair X p f t x := by
  apply pieces_save X p f U large pieces x
  intro inside
  exact one_ne_zero (one.symm.trans (from_first_zero X p U V pos _ b read x inside))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
/-- A single ordinary coordinate ball needs no auxiliary projection.
The point at the chart origin is the actual algebraic center. -/
theorem point_chart_support
    (ball : OpenPartialHomeomorph (Prod Unit E) (ComplexPoint X))
    (all : ball.source = Set.univ)
    (inside : Set.compl (U : Set (ComplexPoint X)) <= ball.target)
    (pos : 0 < p) (large : p <= dim X.left)
    (e : Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int)))
    (x : PeriodDomain X p) (one : rationalPeriod X p (reducedBetti X p pos e) x = 1)
    (b : Module.Dual Rat (OpenGroup (2*p-1) (Min.min V U)))
    (read : overlapReading p pos U V (onUnion X p U V (reducedBetti X p pos e)) b) :
    dim X.left = p /\ patchSaving X p x /\
      Membership.mem (algebraicCycleClassSpan X p) (reducedBetti X p pos e) := by
  let i := CategoryStruct.id X
  let t := ball (Unit.unit, 0)
  have fix (a : Unit) : Point.map i (ball (a, 0)) = t := by cases a; rfl
  have result := chart_support X p i U V ball all t fix inside pos large e x one b read
  refine And.intro result.1.1 (And.intro result.1.2.2.2.2 ?_)
  exact algebraic_of_closed_support X p _ (Exists.intro (centralFiber X i t)
    (And.intro result.1.2.1 result.2))

end
end LegendreTensor.Hodge
