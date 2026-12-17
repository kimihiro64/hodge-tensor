/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SpectralSpace
import Mathlib.Analysis.Convex.Hull

/-!
# Adding readers inside an isometrically embedded convex hull

For a nonempty alphabet, the geometric cost of a shared label depends
only on the occupied sites. Keeping all old readers fixed, the cost
with one additional reader is convex along metric segments. Hence
adding any finite set of readers inside the hull of occupied points
costs nothing. Other fixed readers may lie outside the embedded region.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w t

variable {X I K : Type u} [MetricSpace X] {F : Type w} [Field F]
    {a : Subtype (@IsSiteSet X) -> Real}
    {P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal}

/-- Cost of one label on a set of readers. An empty set is assigned
    zero by convention. All label theorems require a nonempty alphabet. -/
def readerCost (a : Subtype (@IsSiteSet X) -> Real)
    (P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal)
    (L : Type v) [Fintype L] (s : Finset X) : Real :=
  if s.Nonempty then spaceValue a P (fun i : s => i.val) (diagonal s F L) else 0

variable (L : Type v) [Fintype L] [Nonempty L]

private theorem diagonal_ne_zero (I : Type u) [Nonempty I] (F : Type w) [Field F] :
    Not (diagonal I F L = 0) := by
  classical
  intro h
  let z := Classical.arbitrary L
  have e := congrFun h (fun _ => z)
  have val (j : L) : (fun _ : I => j) = (fun _ => z) <-> j = z :=
    Iff.intro (fun eq => congrFun eq (Classical.arbitrary I)) (fun eq => by rw [eq])
  simp [diagonal, val] at e

/-- An occupied site may receive several legs. Only the image matters
    for the shared label comparison. -/
theorem IsSpectralSystem.diagonal_mono [Fintype I] [Nonempty I] [Fintype K]
    (H : IsSpectralSystem a P) (x : I -> X) (y : K -> X)
    (cover : forall i, Exists fun j => y j = x i) :
    spaceValue a P x (diagonal I F L) <= spaceValue a P y (diagonal K F L) := by
  by_cases h : Nontrivial X
  case neg => rw [spaceValue_trivial h, spaceValue_trivial h]
  let : Nontrivial X := h
  have e := exists_site_cover y
  let g := P e.choose
  let r := e.choose_spec.choose
  let l := fun i => r (cover i).choose
  have val (i : I) : (l i).val = x i :=
    (e.choose_spec.choose_spec _).trans (cover i).choose_spec
  let z := Classical.arbitrary L
  rw [H.value_at _ _ e.choose l val, H.value_at _ _ e.choose r e.choose_spec.choose_spec,
    atSites_diagonal F l z, atSites_diagonal F r z]
  let i := Classical.arbitrary I
  let j := (cover i).choose
  have hl : Set.range l (l i) := Exists.intro i rfl
  have hr : Set.range r (l i) := Exists.intro j rfl
  have mono : forall p, Set.range l p -> Set.range r p := by
    intro p hp
    exact Exists.intro (cover hp.choose).choose hp.choose_spec
  have hg : Monotone g := H.2.1 e.choose
  let u := ULift.up.{u} z
  rw [bitPrice_shared g hg _ _ _ hl u, bitPrice_shared g hg _ _ _ hr u]
  have pos : (1 : Real) <= Fintype.card (ULift.{u} L) := by
    exact_mod_cast (show 1 <= Fintype.card (ULift.{u} L) from Fintype.card_pos)
  exact mul_le_mul_of_nonneg_right (labelPrice_mono g hg (H.1 e.choose).le _ hl mono)
    (div_nonneg (Real.log_nonneg pos) (Real.log_pos one_lt_two).le)

/-- Any finite list realizing the given image computes the set cost. -/
theorem IsSpectralSystem.diagonal_eq [Fintype I] [Nonempty I]
    (H : IsSpectralSystem a P) (x : I -> X) (s : Finset X)
    (image : forall p, Membership.mem s p <-> Exists fun i => x i = p) :
    spaceValue a P x (diagonal I F L) = readerCost a P L s := by
  have h (i : I) := (image (x i)).mpr (Exists.intro i rfl)
  have ne : s.Nonempty := Exists.intro _ (h (Classical.arbitrary I))
  let : Nonempty s := ne.to_subtype
  rw [readerCost, ite_eq_left ne]
  exact le_antisymm (H.diagonal_mono L x _ (fun i => Exists.intro (Subtype.mk _ (h i)) rfl))
    (H.diagonal_mono L _ x (fun i => (image i.val).mp i.property))

theorem IsSpectralSystem.reader_mono (H : IsSpectralSystem a P)
    {s t : Finset X} (hs : s.Nonempty) (h : s <= t) :
    readerCost a P L s <= readerCost a P L t := by
  have ht : t.Nonempty := Exists.intro _ (Finset.mem_of_subset h hs.choose_spec)
  let : Nonempty s := hs.to_subtype
  rw [readerCost, ite_eq_left hs, readerCost, ite_eq_left ht]
  exact H.diagonal_mono L _ _ (fun i =>
    Exists.intro (Subtype.mk i.val (Finset.mem_of_subset h i.property)) rfl)

variable [DecidableEq X]

private theorem insert_value (H : IsSpectralSystem a P) (s : Finset X) (p : X) :
    spaceValue a P (fun i : Option s => i.elim p Subtype.val)
      (diagonal (Option s) F L) = readerCost a P L (insert p s) := by
  apply H.diagonal_eq L
  intro z
  rw [Finset.mem_insert]
  constructor
  case mp =>
    intro e
    rcases e with h | h
    case inl => exact Exists.intro none h.symm
    case inr => exact Exists.intro (some (Subtype.mk z h)) rfl
  case mpr =>
    intro e
    rw [<- e.choose_spec]
    cases e.choose
    case none => exact Or.inl rfl
    case some i => exact Or.inr i.property

/-- Convexity of the cost of one extra reader along a metric segment.
    The old readers are fixed and can lie anywhere in the ambient space. -/
theorem IsSpectralSystem.insert_segment_le (H : IsSpectralSystem a P)
    (s : Finset X) {x y z : X} {b : Real} (hb : 0 <= b) (ht : b <= 1)
    (dx : dist z x = (1-b) * dist x y) (dy : dist z y = b * dist x y) :
    readerCost a P L (insert z s) <= b * readerCost a P L (insert x s) +
      (1-b) * readerCost a P L (insert y s) := by
  rw [<- insert_value L H s z, <- insert_value L H s x, <- insert_value L H s y]
  apply H.segment _ (diagonal_ne_zero L _ F) _ _ _ hb ht
  next =>
    intro i
    cases i
    case none => exact dx
    case some => simp
  next =>
    intro i
    cases i
    case none => exact dy
    case some => simp

/-- An extra reader on a segment joining two occupied sites is free. -/
theorem IsSpectralSystem.insert_segment (H : IsSpectralSystem a P)
    {s : Finset X} {x y z : X} (hx : Membership.mem s x) (hy : Membership.mem s y)
    {b : Real} (hb : 0 <= b) (ht : b <= 1)
    (dx : dist z x = (1-b) * dist x y) (dy : dist z y = b * dist x y) :
    readerCost a P L (insert z s) = readerCost a P L s := by
  have h := H.insert_segment_le L s hb ht dx dy
  rw [Finset.insert_eq_of_mem hx, Finset.insert_eq_of_mem hy] at h
  have ne : s.Nonempty := Exists.intro x hx
  exact le_antisymm (by linarith only [h]) (H.reader_mono L ne (Finset.subset_insert _ _))

variable {Y : Type t} [NormedAddCommGroup Y] [NormedSpace Real Y]

private theorem combo_dist (x y : Y) {b c : Real} (hb : 0 <= b) (hc : 0 <= c)
    (sum : b+c=1) :
    And (dist (HSMul.hSMul b x + HSMul.hSMul c y) x = (1-b) * dist x y)
      (dist (HSMul.hSMul b x + HSMul.hSMul c y) y = b * dist x y) := by
  let z := HSMul.hSMul b x + HSMul.hSMul c y
  have ex : z - x = HSMul.hSMul c (y-x) := by
    calc
      _ = z - (HSMul.hSMul b x + HSMul.hSMul c x) := by rw [Convex.combo_self sum x]
      _ = _ := by unfold z; rw [add_sub_add_left_eq_sub, smul_sub]
  have ey : z - y = HSMul.hSMul b (x-y) := by
    calc
      _ = z - (HSMul.hSMul b y + HSMul.hSMul c y) := by rw [Convex.combo_self sum y]
      _ = _ := by unfold z; rw [add_sub_add_right_eq_sub, smul_sub]
  change And (dist z x = _) (dist z y = _)
  have sub : 1-b = c := by linarith only [sum]
  constructor
  case left =>
    rw [dist_eq_norm, ex, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
      sub, dist_eq_norm, norm_sub_rev y]
  case right =>
    rw [dist_eq_norm, ey, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, dist_eq_norm]

/-- The sublevel sets for adding a reader are convex on an isometrically
    embedded region. Only distances between points of the region matter. -/
theorem IsSpectralSystem.insert_sublevel (H : IsSpectralSystem a P)
    (s : Finset X) (f : Y -> X) {D : Set Y} (hd : Convex Real D)
    (iso : forall x, D x -> forall y, D y -> dist (f x) (f y) = dist x y) (r : Real) :
    Convex Real {x | And (D x) (readerCost a P L (insert (f x) s) <= r)} := by
  intro x hx y hy b c hb hc sum
  have hz := hd hx.1 hy.1 hb hc sum
  refine And.intro hz ?_
  let z := HSMul.hSMul b x + HSMul.hSMul c y
  have h := combo_dist x y hb hc sum
  have dx : dist (f z) (f x) = (1-b) * dist (f x) (f y) := by
    rw [iso z hz x hx.1, iso x hx.1 y hy.1]
    exact h.1
  have dy : dist (f z) (f y) = b * dist (f x) (f y) := by
    rw [iso z hz y hy.1, iso x hx.1 y hy.1]
    exact h.2
  have bt : b <= 1 := by linarith only [hc, sum]
  apply le_trans (H.insert_segment_le L s hb bt dx dy)
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 hb)
    (mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr bt))).trans (by linarith only [])

/-- Adding any one point of the hull of occupied points is free. The
    fixed set s may contain further readers outside the region. -/
theorem IsSpectralSystem.insert_hull (H : IsSpectralSystem a P)
    {s : Finset X} (hs : s.Nonempty) (f : Y -> X) {D V : Set Y} (hd : Convex Real D)
    (iso : forall x, D x -> forall y, D y -> dist (f x) (f y) = dist x y)
    (sub : Set.Subset V D) (fixed : forall x, V x -> Membership.mem s (f x))
    {z : Y} (hz : convexHull Real V z) :
    readerCost a P L (insert (f z) s) = readerCost a P L s := by
  let C := {x | And (D x) (readerCost a P L (insert (f x) s) <= readerCost a P L s)}
  have hc : Convex Real C := H.insert_sublevel L s f hd iso _
  have hv : Set.Subset V C := by
    intro x hx
    exact And.intro (sub hx) (by rw [Finset.insert_eq_of_mem (fixed x hx)])
  exact le_antisymm ((convexHull_min hv hc) hz).2
    (H.reader_mono L hs (Finset.subset_insert _ _))

/-- A finite set of additional readers anywhere inside the hull has
    exactly zero total marginal cost. No ordering is prescribed. -/
theorem IsSpectralSystem.union_hull (H : IsSpectralSystem a P)
    {s : Finset X} (hs : s.Nonempty) (f : Y -> X) {D V : Set Y} (hd : Convex Real D)
    (iso : forall x, D x -> forall y, D y -> dist (f x) (f y) = dist x y)
    (sub : Set.Subset V D) (fixed : forall x, V x -> Membership.mem s (f x))
    (t : Finset X) (ht : forall p, Membership.mem t p ->
      Exists fun z => And (convexHull Real V z) (f z = p)) :
    readerCost a P L (Union.union t s) = readerCost a P L s := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.empty_union]
  | insert p t _ ih =>
    have e := ht p (Finset.mem_insert_self _ _)
    have old : (Union.union t s).Nonempty :=
      Exists.intro _ (Finset.mem_union.mpr (Or.inr hs.choose_spec))
    have keep (x : Y) (hx : V x) : Membership.mem (Union.union t s) (f x) :=
      Finset.mem_union.mpr (Or.inr (fixed x hx))
    have step := H.insert_hull L old f hd iso sub keep e.choose_spec.1
    rw [e.choose_spec.2] at step
    rw [Finset.insert_union, step]
    exact ih (fun q hq => ht q (Finset.mem_insert_of_mem hq))

end TensorGeometry.Classes

end
