/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FiberSelection
import FlatMaps

/-!
# Restriction to a general fiber and descent along retractions
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (B : CycleBase) [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
variable {d : Nat} [SmoothOfRelativeDimension d B.hom]

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 3600 in
/-- The fiber is chosen before the source of the immersion or the
cohomology classes. Only the dimension of that source is prescribed. -/
theorem common_fiber (W : CycleBase) [IsIntegral W.left] [Smooth W.hom] [IsProjective W.hom]
    (f : Quiver.Hom W B) (p e : Nat) [SmoothOfRelativeDimension (e+d) W.hom] :
    forall V : Set B.left, IsOpen V -> V.Nonempty ->
    Exists fun y : B.left => Membership.mem V y /\ IsClosed ({y} : Set B.left) /\
      forall (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
        [SmoothOfRelativeDimension e X.hom] (i : Quiver.Hom X W) [IsClosedImmersion i.left],
        (forall x, f.left (i.left x) = y) ->
        forall v : AmbientClass W (2*p), Membership.mem (algebraicCycleClassSpan W p) v ->
          Membership.mem (algebraicCycleClassSpan X p) (periodPull i p v) := by
  intro V oV nonempty
  refine Exists.elim (one_complement W p) (fun Z hz => ?_)
  let := isNoetherian_of_isProjective W
  refine Exists.elim (good_fiber B (d := d) W f p e Z hz.1 V oV nonempty) (fun y hy => ?_)
  refine Exists.intro y (And.intro hy.1 (And.intro hy.2.1 ?_))
  intro X _ _ _ _ i _ hi v hv
  have dep : codimAtLeast X p (inverseSupport i Z) := hy.2.2 X i hi
  have h := (patch_zero_iff_supported W p Z v).mp ((hz.2 v).mpr hv)
  exact algebraic_of_closed_support X p _ (Exists.intro (inverseSupport i Z)
    (And.intro dep (supported_periodPull i p Z v h)))

private theorem push_retraction {A C : TopCat.{0}}
    (i : Quiver.Hom A C) (g : Quiver.Hom C A) (n : Nat)
    (h : forall z : A, g (i z) = z) (b : Homology Rat A n) :
    homologyMap Rat n g (homologyMap Rat n i b) = b := by
  have eq : CategoryStruct.comp i g = CategoryStruct.id A := TopCat.ext h
  have m := homologyMap_comp Rat n i g
  rw [eq, homologyMap_id] at m
  exact DFunLike.congr_fun m.symm b

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1200000 in
private theorem pull_retraction {X W : CycleBase}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral W.left] [Smooth W.hom] [IsProjective W.hom]
    (i : Quiver.Hom X W) (g : Quiver.Hom W X)
    (h : CategoryStruct.comp i g = CategoryStruct.id X) (p : Nat) (v : AmbientClass X (2*p)) :
    periodPull i p (periodPull g p v) = v := by
  have inj : Function.Injective (rationalPeriod X p) := (periodEquiv X (2*p)).injective
  apply inj
  apply LinearMap.ext
  intro b
  rw [periodPull_apply, periodPull_apply]
  apply congrArg (rationalPeriod X p v)
  unfold periodPush
  apply push_retraction
  intro z
  apply Subtype.ext
  change Point.map g (Point.map i z.val) = z.val
  rw [<- Point.map_comp_apply, h, Point.map_id]

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
/-- For a section through the selected fiber, recover algebraicity
of an ambient class from its pullback along the retraction. -/
theorem common_descent (W : CycleBase) [IsIntegral W.left] [Smooth W.hom] [IsProjective W.hom]
    (f : Quiver.Hom W B) (p e : Nat) [SmoothOfRelativeDimension (e+d) W.hom]
    (V : Set B.left) (oV : IsOpen V) (nonempty : V.Nonempty) :
    Exists fun y : B.left => Membership.mem V y /\ IsClosed ({y} : Set B.left) /\
      forall (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
        [SmoothOfRelativeDimension e X.hom] (i : Quiver.Hom X W) (g : Quiver.Hom W X)
        [IsSeparated g.left], CategoryStruct.comp i g = CategoryStruct.id X ->
        (forall x, f.left (i.left x) = y) ->
        forall v : AmbientClass X (2*p), Membership.mem (algebraicCycleClassSpan W p)
          (periodPull g p v) -> Membership.mem (algebraicCycleClassSpan X p) v := by
  refine Exists.elim (common_fiber B (d := d) W f p e V oV nonempty) (fun y hy => ?_)
  refine Exists.intro y (And.intro hy.1 (And.intro hy.2.1 ?_))
  intro X _ _ _ _ i g _ ret fiber v alg
  have eq : CategoryStruct.comp i.left g.left = CategoryStruct.id X.left :=
    congrArg (fun h : Quiver.Hom X X => h.left) ret
  let : IsClosedImmersion (CategoryStruct.comp i.left g.left) := by rw [eq]; infer_instance
  let : IsClosedImmersion i.left := IsClosedImmersion.of_comp i.left g.left
  have mem := hy.2.2 X i fiber _ alg
  rw [pull_retraction i g ret p v] at mem
  exact mem

end
end LegendreTensor.Hodge
