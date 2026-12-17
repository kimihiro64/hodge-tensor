/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import LegendreTensor.Mathlib.Analysis.InnerProductSpace.ProjectionAverage
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ReaderVariation
import Mathlib.Analysis.Convex.Topology

/-!
# From interior tangent widths to the cost of a finite configuration

This is the first variation step of Arithmetic tensor geometry, Theorem 4.2.
The tangent law at a single interior point is an explicit hypothesis.
Contractions transfer it to all interior centers. Its segment values
already give every integrability and moment condition required by the
overlap argument. No tangent identity is needed at a boundary point.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open Filter MeasureTheory ProjectionOverlap

universe u v w t

variable {X : Type u} [MetricSpace X] [DecidableEq X] {F : Type w} [Field F]
    {a : Subtype (@IsSiteSet X) -> Real}
    {P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal}
    (L : Type v) [Fintype L] [Nonempty L]

/-- A shared binary label measures the distance, even when its two
    readers coincide. -/
theorem IsSpectralSystem.reader_pair (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) (x y : X) :
    readerCost a P L (insert x {y}) = dist x y := by
  let s : Finset X := insert x {y}
  have ne : s.Nonempty := Finset.insert_nonempty _ _
  by_cases h : Nontrivial X
  case neg =>
    rw [readerCost, ite_eq_left ne, spaceValue_trivial h,
      (not_nontrivial_iff_subsingleton.mp h).elim x y, dist_self]
  let : Nontrivial X := h
  let : Nonempty s := ne.to_subtype
  have e := exists_site_cover (fun i : s => i.val)
  let d := e.choose
  let r := e.choose_spec.choose
  have val (i : s) : (r i).val = i.val := e.choose_spec.choose_spec i
  let i : s := Subtype.mk x (Finset.mem_insert_self _ _)
  let j : s := Subtype.mk y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have range : Set.range r = fun p => p = r i \/ p = r j := by
    funext p
    apply propext
    constructor
    case mp =>
      intro u
      rw [<- u.choose_spec]
      rcases Finset.mem_insert.mp u.choose.property with hx | hy
      case inl => exact Or.inl (congrArg r (Subtype.ext hx))
      case inr => exact Or.inr (congrArg r (Subtype.ext (Finset.mem_singleton.mp hy)))
    case mpr =>
      intro u
      exact u.elim (fun h => Exists.intro i h.symm) (fun h => Exists.intro j h.symm)
  let z := Classical.arbitrary L
  have hi : Set.range r (r i) := Exists.intro i rfl
  rw [readerCost, ite_eq_left ne, H.value_at _ _ d r val, atSites_diagonal F r z,
    bitPrice_shared (P d) (H.2.1 d) _ _ _ hi (ULift.up.{u} z), Fintype.card_ulift, size,
    Nat.cast_ofNat, div_self (Real.log_pos one_lt_two).ne', mul_one, range]
  have price := H.2.2.2 d (r i) (r j)
  rw [val, val] at price
  exact price

variable {Y : Type t} [NormedAddCommGroup Y] [InnerProductSpace Real Y]
    {U : Type*} [MeasurableSpace U] (m : Measure U)
    (l : U -> LinearMap (RingHom.id Real) Y Real) {k : Real}

/-- Readers with the prescribed velocities about y. -/
def movingSites (g : Y -> X) (y : Y) (s : Finset Y) (h : Real) : Finset X :=
  s.image (fun v => g (y + HSMul.hSMul h v))

/-- A single support average describes the rescaled costs of all
    finite configurations about y as displacement tends to zero
    through positive values. -/
def HasTangentWidths (a : Subtype (@IsSiteSet X) -> Real)
    (P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal)
    (k : Real) (g : Y -> X) (y : Y) : Prop :=
  forall s : Finset Y, s.Nonempty ->
    Tendsto (fun h : Real => readerCost a P L (movingSites g y s h) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (width m l k s))

variable [DecidableEq Y]

/-- Only tangents at the origin are needed to calibrate the common
    projection law against every segment length. -/
theorem IsSpectralSystem.tangent_segment (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) (g : Y -> X) {D : Set Y} (zero : interior D 0)
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)
    (base : HasTangentWidths L m l a P k g 0) (v : Y) :
    width m l k (insert 0 {v}) = Norm.norm v := by
  have id0 : Tendsto (fun h : Real => h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have line := id0.smul_const v
  rw [zero_smul] at line
  have small := line.eventually (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp zero))
  have pos : Filter.Eventually (fun h : Real => 0 < h) (nhdsWithin 0 (Set.Ioi 0)) :=
    eventually_mem_set.mpr (self_mem_nhdsWithin (a := (0 : Real)) (s := Set.Ioi 0))
  apply tendsto_nhds_unique (base (insert 0 {v}) (Finset.insert_nonempty _ _))
  refine tendsto_const_nhds.congr' ?_
  refine (small.and pos).mono ?_
  intro h hh
  simp only [movingSites, Finset.image_insert, Finset.image_singleton, smul_zero, zero_add,
    H.reader_pair L size, iso 0 (interior_subset zero) _ hh.1, dist_zero_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hh.2]
  exact ((div_eq_iff hh.2.ne').mpr (mul_comm _ _)).symm

omit [MetricSpace X] [Nonempty L] in
/-- At fixed radial and velocity scales, two tangent limits
    at the same center give the limit of its insertion quotient. -/
theorem limit_readerQuotient (g : Y -> X) {s : Finset Y} (hs : s.Nonempty)
    (t r : Real) (v : Y)
    (atv : HasTangentWidths L m l a P k g (HSMul.hSMul t v)) :
    Tendsto (readerQuotient L a P g s t r v)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds
        (width m l k (insert v (velocities s r v)) - width m l k (velocities s r v))) := by
  have first := atv (insert v (velocities s r v)) (Finset.insert_nonempty _ _)
  have second := atv (velocities s r v) (hs.image _)
  refine (first.sub second).congr' (Filter.Eventually.of_forall ?_)
  intro h
  simp only [readerQuotient, movingSites, velocities, Finset.image_insert, Finset.image_image,
    Function.comp_def, nearSites, add_smul, smul_smul, sub_div]

omit [DecidableEq Y] in
/-- In a convex region with interior origin, a common interior
    tangent law determines the exact cost of every finite nonempty
    configuration whose convex hull contains the origin. Neither
    differentiability nor a rate of convergence is assumed. -/
theorem IsSpectralSystem.reader_eq_width (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) (hk : 0 <= k) (g : Y -> X) {D : Set Y}
    (hd : Convex Real D) (zero : interior D 0)
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)
    (tangent : forall y, interior D y -> HasTangentWidths L m l a P k g y)
    (s : Finset Y) (hs : s.Nonempty) (sub : Set.Subset (s : Set Y) D)
    (origin : convexHull Real (s : Set Y) 0) :
    readerCost a P L (s.image g) = width m l k s := by
  classical
  have base := tangent 0 zero
  have moments := segment_moments m l (H.tangent_segment L m l size g zero iso base)
  have rays (b : Real) (hb : 0 < b) (hb' : b <= 1) (v : Y) (hv : Membership.mem s v) :
      D (HSMul.hSMul b v) := by
    have c := hd (interior_subset zero) (sub hv) (sub_nonneg.mpr hb') hb.le
      (sub_add_cancel 1 b)
    rw [smul_zero, zero_add] at c
    exact c
  have start : Tendsto (fun h : Real => readerCost a P L (radialSites g s h) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (width m l k s)) := by
    simpa only [movingSites, zero_add, radialSites] using base s hs
  have last : radialSites g s 1 = s.image g := by simp only [radialSites, one_smul]
  rw [<- last]
  refine H.radial_eq_of_limits L g hd iso hs (interior_subset zero) rays
    (width m l k s) (penalty s) start ?_
  intro t ht ht' r hr
  refine Exists.intro _ (And.intro (width_increment m l moments.1 hk moments.2 s hs origin hr) ?_)
  intro v hv
  have inside : interior D (HSMul.hSMul t v) := by
    have c := hd.combo_interior_self_mem_interior zero (sub hv) (sub_pos.mpr ht') ht.le
      (sub_add_cancel 1 t)
    rw [smul_zero, zero_add] at c
    exact c
  exact limit_readerQuotient L m l g hs t r v (tangent _ inside)

private theorem positive_step : Filter.Eventually (fun h : Real => 0 < h)
    (nhdsWithin 0 (Set.Ioi 0)) :=
  eventually_mem_set.mpr (self_mem_nhdsWithin (a := (0 : Real)) (s := Set.Ioi 0))

private theorem small_step : Tendsto (fun h : Real => h)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

omit [DecidableEq Y] in
private theorem beyond {D : Set Y} (x y : Y) (hy : interior D y) :
    Exists fun b : Real => 0 < b /\ b <= 1 /\
      Exists fun z => D z /\ z + HSMul.hSMul b (x-z) = y := by
  have f := (small_step.smul_const (x-y)).const_sub y
  rw [zero_smul, sub_zero] at f
  have near := f.eventually (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hy))
  have e := (positive_step.and near).exists
  let a := e.choose
  have ha : 0 < a := e.choose_spec.1
  have pos := add_pos zero_lt_one ha
  let z := y - HSMul.hSMul a (x-y)
  have rel : x-z = HSMul.hSMul (1+a) (x-y) := by
    unfold z
    rw [add_smul, one_smul, sub_eq_add_neg x, neg_sub, sub_eq_add_neg _ y,
      add_comm _ (-y), <- add_assoc, <- sub_eq_add_neg]
  refine Exists.intro (a / (1+a)) (And.intro (div_pos ha pos)
    (And.intro ((div_le_one pos).mpr (le_add_of_nonneg_left zero_le_one))
      (Exists.intro z (And.intro e.choose_spec.2 ?_))))
  rw [rel, smul_smul, <- (div_eq_iff pos.ne').mp (show a / (1+a) = a / (1+a) from rfl)]
  exact sub_add_cancel y (HSMul.hSMul a (x-y))

omit [DecidableEq Y] in
private theorem moving_inside {D : Set Y} (x : Y) (hx : interior D x) (s : Finset Y) :
    Filter.Eventually (fun h : Real => forall v, Membership.mem s v ->
      D (x + HSMul.hSMul h v)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine (eventually_all_finset s).mpr ?_
  intro v _
  have f := (small_step.smul_const v).const_add x
  rw [zero_smul, add_zero] at f
  exact f.eventually (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hx))

private theorem rescale_right {b : Real} (hb : 0 < b) :
    Tendsto (fun h : Real => b*h) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.mpr (And.intro ?_ ?_)
  next => simpa only [mul_zero] using small_step.const_mul b
  next => exact positive_step.mono fun _ hh => mul_pos hb hh

omit [DecidableEq Y] in
private theorem compare_centers (H : IsSpectralSystem a P) (g : Y -> X) {D : Set Y}
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)
    (x y : Y) (hx : interior D x) (hy : interior D y) (s : Finset Y) (hs : s.Nonempty) :
    Exists fun b : Real => 0 < b /\ Filter.Eventually (fun h : Real =>
      readerCost a P L (movingSites g y s (b*h)) / (b*h) <=
        readerCost a P L (movingSites g x s h) / h) (nhdsWithin 0 (Set.Ioi 0)) := by
  classical
  have selB := beyond x y hy
  let b := selB.choose
  have B := selB.choose_spec
  have selZ := B.2.2
  let z := selZ.choose
  have Z := selZ.choose_spec
  refine Exists.intro b (And.intro B.1 ?_)
  have center := (rescale_right B.1).eventually (moving_inside y hy s)
  refine (positive_step.and ((moving_inside x hx s).and center)).mono ?_
  intro h hh
  let q := fun v => x-z + HSMul.hSMul h v
  let G := fun v => g (z+v)
  let E : Set Y := fun v => D (z+v)
  have f (u : Y) (hu : E u) (v : Y) (hv : E v) : dist (G u) (G v) = dist u v :=
    (iso _ hu _ hv).trans (dist_add_left _ _ _)
  have zero : E 0 := by
    change D (z+0)
    rw [add_zero]
    exact Z.1
  have l (v : Y) : z + HSMul.hSMul b (q v) = y + HSMul.hSMul (b*h) v := by
    unfold q
    rw [smul_add, <- add_assoc, Z.2, smul_smul]
  have r (v : Y) : z + HSMul.hSMul (1 : Real) (q v) = x + HSMul.hSMul h v := by
    unfold q
    rw [one_smul, <- add_assoc, add_comm z, sub_add_cancel]
  have left : forall v, Membership.mem (s.image q) v -> E (HSMul.hSMul b v) := by
    intro v hv
    have i := Finset.mem_image.mp hv
    unfold E
    rw [<- i.choose_spec.2, l]
    exact hh.2.2 _ i.choose_spec.1
  have right : forall v, Membership.mem (s.image q) v -> E (HSMul.hSMul (1 : Real) v) := by
    intro v hv
    have i := Finset.mem_image.mp hv
    unfold E
    rw [<- i.choose_spec.2, r]
    exact hh.2.1 _ i.choose_spec.1
  have cmp := H.radial_ratio L G f (hs.image q) zero left right B.1.le B.2.1 zero_lt_one
  simp only [radialSites, G, Finset.image_image, Function.comp_def, l, r, one_mul] at cmp
  rw [<- div_div, div_le_div_iff_of_pos_right hh.1]
  have cancel (v : Real) : v / b * b = v := ((div_eq_iff B.1.ne').mp rfl).symm
  apply le_of_mul_le_mul_right _ B.1
  rw [cancel, mul_comm _ b]
  exact cmp

omit [DecidableEq Y] in
/-- Interior tangent laws transfer between centers by contracting
    about a third point, first in one direction and then in reverse.
    Only the two interiors and the isometry on D are used here. -/
theorem IsSpectralSystem.transfer_tangent (H : IsSpectralSystem a P)
    (g : Y -> X) {D : Set Y}
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)
    (x y : Y) (hx : interior D x) (hy : interior D y)
    (base : HasTangentWidths L m l a P k g x) :
    HasTangentWidths L m l a P k g y := by
  intro s hs
  have selB := compare_centers L H g iso x y hx hy s hs
  let b := selB.choose
  have B := selB.choose_spec
  have selC := compare_centers L H g iso y x hy hx s hs
  let c := selC.choose
  have C := selC.choose_spec
  have step : Tendsto (fun h : Real => h / b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr (And.intro ?_ ?_)
    next => simpa only [zero_div] using small_step.div_const b
    next => exact positive_step.mono fun _ hh => div_pos hh B.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((base s hs).comp (rescale_right C.1)) ((base s hs).comp step) C.2 ?_
  refine (step.eventually B.2).mono ?_
  intro h hh
  have e : b * (h / b) = h := (mul_comm _ _).trans ((div_eq_iff B.1.ne').mp rfl).symm
  rw [e] at hh
  exact hh

omit [DecidableEq Y] in
/-- A width law at one interior point suffices for the entire
    first variation argument. -/
theorem IsSpectralSystem.reader_eq_width_of_tangent (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) (hk : 0 <= k) (g : Y -> X) {D : Set Y}
    (hd : Convex Real D) (zero : interior D 0)
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)
    (x : Y) (hx : interior D x) (base : HasTangentWidths L m l a P k g x)
    (s : Finset Y) (hs : s.Nonempty) (sub : Set.Subset (s : Set Y) D)
    (origin : convexHull Real (s : Set Y) 0) :
    readerCost a P L (s.image g) = width m l k s :=
  H.reader_eq_width L m l size hk g hd zero iso
    (fun y hy => H.transfer_tangent L m l g iso x y hx hy base) s hs sub origin

end TensorGeometry.Classes

end
