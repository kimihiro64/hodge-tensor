/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TriangleDensity
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Binary reader price on an arbitrary convex chart

Choose a point of relative interior inside the finite configuration's
convex hull. Pull the calibrated projections back to its difference
space. Translation cancels between opposite directions, so no change
of measure is required. The ambient space can be infinite dimensional.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

section Center

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace Real E]

private theorem full_span (s : Set E) (zero : s 0)
    (sp : Submodule.span Real s = (Top.top : Submodule Real E)) :
    affineSpan Real s = Top.top := by
  let A := affineSpan Real s
  have h0 : Membership.mem A 0 := subset_affineSpan Real s zero
  have sub : Submodule.span Real s <= A.direction := by
    apply Submodule.span_le.mpr
    intro x hx
    have h := AffineSubspace.vsub_mem_direction (subset_affineSpan Real s hx) h0
    change Membership.mem A.direction (x-0) at h
    rwa [sub_zero] at h
  rw [sp] at sub
  apply top_unique
  intro x _
  have h := AffineSubspace.vadd_mem_of_mem_direction
    (show Membership.mem A.direction x from sub trivial) h0
  change Membership.mem A (x + 0) at h
  rwa [add_zero] at h

private theorem center_hull [DecidableEq E] (t : Finset E) (p : E)
    (hp : interior (convexHull Real (t : Set E)) p) :
    interior (convexHull Real ((t.image (fun x => x + -p)) : Set E)) 0 := by
  let B := convexHull Real ((t.image (fun x => x + -p)) : Set E)
  let U := Set.preimage (fun x => x+p) (interior (convexHull Real (t : Set E)))
  have hU : IsOpen U := isOpen_interior.preimage (continuous_id.add continuous_const)
  have h0 : U 0 := by
    change interior (convexHull Real (t : Set E)) (0+p)
    rwa [zero_add]
  have sub : Set.Subset (t : Set E) (Set.preimage (fun x => x + -p) B) := by
    intro x hx
    exact subset_convexHull Real _ (Finset.mem_image_of_mem _ hx)
  have cv : Convex Real (Set.preimage (fun x => x + -p) B) :=
    Convex.affine_preimage (AffineEquiv.vaddConst Real (-p)).toAffineMap
      (convex_convexHull Real _)
  apply interior_maximal _ hU h0
  intro x hx
  have h := convexHull_min sub cv (interior_subset (show
    Membership.mem (interior (convexHull Real (t : Set E))) (x+p) from hx))
  change B (x+p + -p) at h
  rwa [add_assoc, add_neg_cancel, add_zero] at h

/-- Transport to a finite-dimensional space with zero in the
    interior of the translated convex hull. -/
theorem exists_centered_model [DecidableEq E] {s : Finset E} (hs : s.Nonempty) :
    Exists fun D : Submodule Real E => FiniteDimensional Real D /\
      Exists fun b : E => Exists fun t : Finset D =>
        t.Nonempty /\ t.image (fun x => x.val + b) = s /\
          interior (convexHull Real (t : Set D)) 0 := by
  classical
  let a := hs.choose
  let r := s.image (fun x => x-a)
  let D := Submodule.span Real (r : Set E)
  have fd : FiniteDimensional Real D := FiniteDimensional.span_of_finite Real r.finite_toSet
  let j := fun x : r => (Subtype.mk x.val (show Membership.mem D x.val from
    Submodule.subset_span x.property) : D)
  let t := Finset.univ.image j
  have coe : t.image D.subtype = r := by
    ext x
    rw [Finset.image_image, Finset.mem_image]
    constructor
    case mp =>
      intro h
      rw [<- h.choose_spec.2]
      exact h.choose.property
    case mpr =>
      intro h
      exact Exists.intro (Subtype.mk x h) (And.intro (Finset.mem_univ _) rfl)
  have span : Submodule.span Real (t : Set D) = Top.top := by
    apply Submodule.map_injective_of_injective D.subtype_injective
    rw [Submodule.map_span, <- Finset.coe_image, coe, Submodule.map_subtype_top]
  have z : Membership.mem r (0 : E) :=
    Finset.mem_image.mpr (Exists.intro a (And.intro hs.choose_spec (sub_self a)))
  have zt : Membership.mem t (0 : D) :=
    Finset.mem_image.mpr (Exists.intro (Subtype.mk 0 z) (And.intro (Finset.mem_univ _)
      (Subtype.ext rfl)))
  have hi := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    (full_span (t : Set D) zt span)
  let p := hi.choose
  let T := t.image (fun x => x + -p)
  refine Exists.intro D (And.intro fd (Exists.intro (p.val+a) (Exists.intro T
    (And.intro ((show t.Nonempty from Exists.intro 0 zt).image _) (And.intro ?_
      (center_hull t p hi.choose_spec))))))
  have eq : T.image (fun x => x.val + (p.val+a)) = r.image (fun x => x+a) := by
    rw [<- coe]
    unfold T
    rw [Finset.image_image, Finset.image_image (f := D.subtype)]
    apply Finset.image_congr
    intro x _
    change x.val + -p.val + (p.val+a) = x.val + a
    rw [add_assoc, <- add_assoc (-p.val), neg_add_cancel, zero_add]
  rw [eq]
  unfold r
  rw [Finset.image_image]
  have idEq : Function.comp (fun x => x+a) (fun x => x-a) = id := by
    funext x
    exact sub_add_cancel x a
  rw [idEq, Finset.image_id]

end Center

open MeasureTheory ProjectionOverlap

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E] [DecidableEq E]
    {U : Type*} [MeasurableSpace U] (m : Measure U)
    (l : U -> LinearMap (RingHom.id Real) E Real) {k : Real}

private theorem peak_shift (p : LinearMap (RingHom.id Real) E Real)
    (D : Submodule Real E) (b : E) {t : Finset D} (ht : t.Nonempty) :
    peak (t.image (fun x => x.val + b)) p = peak t (p.comp D.subtype) + p b := by
  let j := fun x : D => x.val + b
  have a := peak_spec _ (ht.image j) p
  have d := peak_spec t ht (p.comp D.subtype)
  apply le_antisymm
  next =>
    have e := Finset.mem_image.mp a.2.choose_spec.1
    rw [<- a.2.choose_spec.2, <- e.choose_spec.2]
    unfold j
    rw [map_add]
    exact add_le_add (d.1 e.choose e.choose_spec.1) le_rfl
  next =>
    have h := a.1 _ (Finset.mem_image_of_mem j d.2.choose_spec.1)
    rw [<- d.2.choose_spec.2]
    unfold j at h
    rw [map_add] at h
    exact h

private theorem width_shift (fin : forall x, Integrable (fun w => l w x) m)
    (D : Submodule Real E) (b : E) {t : Finset D} (ht : t.Nonempty) (k : Real) :
    width m l k (t.image (fun x => x.val + b)) =
      width m (fun w => (l w).comp D.subtype) k t + k * integral m (fun w => l w b) := by
  have h := peak_integrable m (fun w => (l w).comp D.subtype)
    (fun x => fin x.val) t
  simp only [width, peak_shift _ D b ht]
  rw [integral_add h (fin b), mul_add]

/-- Pull back both signs of each linear form. The translation
    cancels with no symmetry assumption on the measure. -/
theorem symmetricWidth_shift (fin : forall x, Integrable (fun w => l w x) m)
    (D : Submodule Real E) (b : E) {t : Finset D} (ht : t.Nonempty) (k : Real) :
    symmetricWidth m l k (t.image (fun x => x.val + b)) =
      symmetricWidth m (fun w => (l w).comp D.subtype) k t := by
  have hn : forall x, Integrable (fun w => (-l w) x) m := fun x => (fin x).neg
  rw [symmetricWidth, width_shift m l fin D b ht,
    width_shift m (fun w => -l w) hn D b ht, symmetricWidth]
  have h : (fun w => (-l w).comp D.subtype) = (fun w => -((l w).comp D.subtype)) := rfl
  rw [h]
  simp only [LinearMap.neg_apply, integral_neg]
  ring

private theorem restriction_segments
    (seg : forall x, width m l k (insert 0 {x}) = Norm.norm x)
    (D : Submodule Real E) [DecidableEq D] (x : D) :
    width m (fun w => (l w).comp D.subtype) k (insert 0 {x}) = Norm.norm x := by
  have h := seg x.val
  simp only [width, peak_pair, Submodule.norm_coe] at h
  simpa only [width, peak_pair, LinearMap.comp_apply, Submodule.subtype_apply] using h

/-- On any convex chart the price of a shared bit equals the
    symmetrized width of the configuration. Neither an ambient
    finite dimension nor any interior or origin condition is needed. -/
theorem IsSpectralSystem.reader_convex_chart {Z : Type u} [MetricSpace Z] [DecidableEq Z]
    {F : Type w} [Field F] (L : Type v) [Fintype L] [Nonempty L]
    {a : Subtype (@IsSiteSet Z) -> Real}
    {P : forall s : Subtype (@IsSiteSet Z), RingHom (Classes.{u, max v u, w} s.val F) NNReal}
    (H : IsSpectralSystem a P) (size : Fintype.card L = 2) (hk : 0 <= k)
    (seg : forall x, width m l k (insert 0 {x}) = Norm.norm x)
    (g : E -> Z) {V : Set E} (hd : Convex Real V)
    (iso : forall x, V x -> forall y, V y -> dist (g x) (g y) = dist x y)
    {s : Finset E} (hs : s.Nonempty) (sub : Set.Subset (s : Set E) V) :
    readerCost a P L (s.image g) = symmetricWidth m l k s := by
  classical
  have ex := exists_centered_model hs
  let D := ex.choose
  have fd : FiniteDimensional Real D := ex.choose_spec.1
  let b := ex.choose_spec.2.choose
  let t := ex.choose_spec.2.choose_spec.choose
  have ht : t.Nonempty := ex.choose_spec.2.choose_spec.choose_spec.1
  let j := fun x : D => x.val + b
  have eq : t.image j = s := ex.choose_spec.2.choose_spec.choose_spec.2.1
  let B := convexHull Real (t : Set D)
  have hz : interior B 0 := ex.choose_spec.2.choose_spec.choose_spec.2.2
  have small : Set.Subset (t : Set D) (Set.preimage j V) := by
    intro x hx
    apply sub
    rw [<- eq]
    exact Finset.mem_image_of_mem j hx
  have cv : Convex Real (Set.preimage j V) := Convex.affine_preimage
    ((AffineEquiv.vaddConst Real b).toAffineMap.comp D.subtype.toAffineMap) hd
  have cover := convexHull_min small cv
  have isom (x : D) (hx : B x) (y : D) (hy : B y) :
      dist (g (j x)) (g (j y)) = dist x y := by
    rw [iso _ (cover hx) _ (cover hy)]
    unfold j
    rw [dist_add_right]
    rfl
  have h := H.reader_chart_of_segments m (fun w => (l w).comp D.subtype) L size hk
    (restriction_segments m l seg D) (fun x => g (j x)) (convex_convexHull Real (t : Set D))
      hz isom ht (subset_convexHull Real _) (interior_subset hz)
  have shift := symmetricWidth_shift m l (segment_moments m l seg).1 D b ht k
  rw [<- eq, Finset.image_image, shift]
  exact h

end TensorGeometry.Classes

end
