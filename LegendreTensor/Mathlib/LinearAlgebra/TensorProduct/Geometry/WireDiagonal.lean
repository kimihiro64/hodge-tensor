/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ProgressionGrid
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TangentSystem
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TrianglePrice

/-!
# The price of a shared label on a triangle

The three-wire restriction gives the half-perimeter bound in a
metric spectral space. On a normed space the reflected comparison
forces equality even with an arbitrary nonempty set of old readers.
This also gives finite upper and lower comparisons by sums of
triangles and convex containment.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open scoped Pointwise

universe u v w

section Metric

variable {X : Type u} [MetricSpace X] [DecidableEq X] {F : Type w} [Field F]
    {a : Subtype (@IsSiteSet X) -> Real}
    {P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal}
    (L : Type v) [Fintype L] [Nonempty L]

/-- Any triple of readers in an ordinary metric spectral space
    costs at most half the perimeter. -/
theorem IsSpectralSystem.reader_triangle_le (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) (x y z : X) :
    2 * readerCost a P L (tripleSet x y z) <= dist x y + dist y z + dist z x := by
  let s := tripleSet x y z
  have ne : s.Nonempty := Finset.insert_nonempty _ _
  by_cases h : Nontrivial X
  case neg =>
    rw [readerCost, ite_eq_left ne, spaceValue_trivial h, mul_zero]
    exact add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
  let : Nontrivial X := h
  let : Nonempty s := ne.to_subtype
  have e := exists_site_cover (fun i : s => i.val)
  let d := e.choose
  let r := e.choose_spec.choose
  have val (i : s) : (r i).val = i.val := e.choose_spec.choose_spec i
  let i : s := Subtype.mk x (Finset.mem_insert_self _ _)
  let j : s := Subtype.mk y (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  let k : s := Subtype.mk z (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have range : Set.range r = fun p => p = r i \/ p = r j \/ p = r k := by
    funext p
    apply propext
    constructor
    case mp =>
      intro u
      rw [<- u.choose_spec]
      rcases Finset.mem_insert.mp u.choose.property with hx | h1
      case inl => exact Or.inl (congrArg r (Subtype.ext hx))
      case inr =>
        apply Or.inr
        rcases Finset.mem_insert.mp h1 with hy | hz
        case inl => exact Or.inl (congrArg r (Subtype.ext hy))
        case inr => exact Or.inr (congrArg r (Subtype.ext (Finset.mem_singleton.mp hz)))
    case mpr =>
      intro u
      rcases u with u | u | u
      next => exact Exists.intro i u.symm
      next => exact Exists.intro j u.symm
      next => exact Exists.intro k u.symm
  let a0 := Classical.arbitrary L
  have hi : Set.range r (r i) := Exists.intro i rfl
  rw [readerCost, ite_eq_left ne, H.value_at _ _ d r val, atSites_diagonal F r a0,
    bitPrice_shared (P d) (H.2.1 d) _ _ _ hi (ULift.up.{u} a0), Fintype.card_ulift, size,
    Nat.cast_ofNat, div_self (Real.log_pos one_lt_two).ne', mul_one, range]
  have price := triangle_label_le (P d) (H.2.1 d) (H.1 d).le (r i) (r j) (r k)
  rw [H.2.2.2, H.2.2.2, H.2.2.2, val, val, val] at price
  exact price

end Metric

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace Real X]
    [DecidableEq X] {F : Type w} [Field F]
    {a : Subtype (@IsSiteSet X) -> Real}
    {P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal}
    (L : Type v) [Fintype L] [Nonempty L]

/-- Adding the three vertices increases the binary reader price by
    half the perimeter. No homogeneity or distinctness is assumed. -/
theorem IsSpectralSystem.reader_add_triangle (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) {s : Finset X} (hs : s.Nonempty) (x y z : X) :
    readerCost a P L (s + tripleSet x y z) =
      readerCost a P L s + (dist x y + dist y z + dist z x) / 2 :=
  H.reader_add_triangle_of_bound L size (H.reader_triangle_le L size) hs x y z

omit [NormedSpace Real X] [DecidableEq X] in
private theorem zero_cost (H : IsSpectralSystem a P) (size : Fintype.card L = 2) :
    readerCost a P L {(0 : X)} = 0 := by
  classical
  have h := H.reader_pair L size 0 0
  rwa [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), dist_self] at h

/-- Price of a triangle on its own in a real normed space. -/
theorem IsSpectralSystem.reader_triangle (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) (x y z : X) :
    readerCost a P L (tripleSet x y z) = (dist x y + dist y z + dist z x) / 2 := by
  have h := H.reader_add_triangle L size (Finset.singleton_nonempty (0 : X)) x y z
  rw [zero_cost L H size, zero_add] at h
  change readerCost a P L (0 + tripleSet x y z) = _ at h
  rwa [zero_add] at h

/-- Finite sums of choices of one vertex from each triple. -/
def triangleSum (ts : List (Prod X (Prod X X))) : Finset X :=
  ts.foldr (fun t s => s + tripleSet t.1 t.2.1 t.2.2) {0}

/-- The sum of the half-perimeters, in the same units as the wire
    distances. -/
def triangleBudget (ts : List (Prod X (Prod X X))) : Real :=
  (ts.map (fun t => (dist t.1 t.2.1 + dist t.2.1 t.2.2 + dist t.2.2 t.1) / 2)).sum

omit [NormedSpace Real X] in
theorem triangleSum_nonempty (ts : List (Prod X (Prod X X))) :
    (triangleSum ts).Nonempty := by
  induction ts with
  | nil => exact Finset.singleton_nonempty 0
  | cons t ts ih =>
    exact Finset.add_nonempty.mpr (And.intro ih (Finset.insert_nonempty _ _))

/-- All shared Minkowski summands are charged exactly once. -/
theorem IsSpectralSystem.reader_add_triangles (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) {s : Finset X} (hs : s.Nonempty)
    (ts : List (Prod X (Prod X X))) :
    readerCost a P L (s + triangleSum ts) = readerCost a P L s + triangleBudget ts := by
  induction ts with
  | nil =>
    change readerCost a P L (s + 0) = readerCost a P L s + 0
    rw [add_zero, add_zero]
  | cons t ts ih =>
    change readerCost a P L (s + (triangleSum ts + tripleSet t.1 t.2.1 t.2.2)) =
      readerCost a P L s +
        ((dist t.1 t.2.1 + dist t.2.1 t.2.2 + dist t.2.2 t.1) / 2 + triangleBudget ts)
    have h := Finset.add_nonempty.mpr (And.intro hs (triangleSum_nonempty ts))
    rw [<- add_assoc, H.reader_add_triangle L size h, ih, add_assoc,
      add_comm (triangleBudget ts)]

theorem IsSpectralSystem.reader_triangles (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) (ts : List (Prod X (Prod X X))) :
    readerCost a P L (triangleSum ts) = triangleBudget ts := by
  have h := H.reader_add_triangles L size (Finset.singleton_nonempty (0 : X)) ts
  rw [zero_cost L H size, zero_add] at h
  change readerCost a P L (0 + triangleSum ts) = _ at h
  rwa [zero_add] at h

/-- A signed comparison by three finite triangle lists. The third
    list absorbs the error in both containments. -/
def TriangleBracket (s : Finset X) (p q e : List (Prod X (Prod X X))) : Prop :=
  Set.Subset ((s + triangleSum q : Finset X) : Set X)
      (convexHull Real ((triangleSum p + triangleSum e : Finset X) : Set X)) /\
    Set.Subset (triangleSum p : Set X)
      (convexHull Real ((s + triangleSum q + triangleSum e : Finset X) : Set X))

/-- The geometric approximation requirement. There is no price
    function or spectral system in this condition. -/
def TriangleApprox (s : Finset X) : Prop :=
  forall b : Real, 0 < b ->
    Exists fun p => Exists fun q => Exists fun e =>
      TriangleBracket s p q e /\ triangleBudget e < b

theorem TriangleBracket.estimate {s : Finset X} (hs : s.Nonempty)
    {p q e : List (Prod X (Prod X X))} (h : TriangleBracket s p q e)
    (f : Finset X -> Real)
    (mono : forall a b : Finset X, a.Nonempty -> b.Nonempty ->
      Set.Subset (a : Set X) (convexHull Real (b : Set X)) -> f a <= f b)
    (value : forall t, f (triangleSum t) = triangleBudget t)
    (add : forall a : Finset X, a.Nonempty -> forall t,
      f (a + triangleSum t) = f a + triangleBudget t) :
    abs (f s - (triangleBudget p - triangleBudget q)) <= triangleBudget e := by
  have qn := Finset.add_nonempty.mpr (And.intro hs (triangleSum_nonempty q))
  have pn := triangleSum_nonempty p
  have en := triangleSum_nonempty e
  have u := mono _ _ qn (Finset.add_nonempty.mpr (And.intro pn en)) h.1
  have l := mono _ _ pn (Finset.add_nonempty.mpr (And.intro qn en)) h.2
  rw [add s hs, add _ pn, value] at u
  rw [value, add _ qn, add s hs] at l
  apply abs_le.mpr
  constructor <;> linarith only [u, l]

omit [DecidableEq X] in
theorem IsSpectralSystem.reader_hull_mono (H : IsSpectralSystem a P)
    {s t : Finset X} (hs : s.Nonempty) (ht : t.Nonempty)
    (sub : Set.Subset (s : Set X) (convexHull Real (t : Set X))) :
    readerCost a P L s <= readerCost a P L t := by
  classical
  have h := H.union_hull L ht (fun x => x) (show Convex Real (Set.univ : Set X) from convex_univ)
    (fun _ _ _ _ => rfl) (Set.subset_univ (t : Set X)) (fun _ hp => hp)
    s (fun p hp => Exists.intro p (And.intro (sub hp) rfl))
  exact (H.reader_mono L hs Finset.subset_union_left).trans h.le

/-- A finite numerical bracket for the binary price. -/
theorem IsSpectralSystem.reader_bracket (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) {s : Finset X} (hs : s.Nonempty)
    {p q e : List (Prod X (Prod X X))} (h : TriangleBracket s p q e) :
    abs (readerCost a P L s - (triangleBudget p - triangleBudget q)) <= triangleBudget e :=
  h.estimate hs (readerCost a P L)
    (fun _ _ ha hb => H.reader_hull_mono L ha hb)
    (H.reader_triangles L size) (fun _ ha => H.reader_add_triangles L size ha)

open MeasureTheory ProjectionOverlap

section Width

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E] [DecidableEq E]
    {U : Type*} [MeasurableSpace U] (m : Measure U)
    (l : U -> LinearMap (RingHom.id Real) E Real) {k : Real}

private theorem peak_sum {s t : Finset E} (hs : s.Nonempty) (ht : t.Nonempty)
    (p : LinearMap (RingHom.id Real) E Real) :
    peak (s+t) p = peak s p + peak t p := by
  have A := peak_spec s hs p
  have B := peak_spec t ht p
  have C := peak_spec (s+t) (Finset.add_nonempty.mpr (And.intro hs ht)) p
  apply le_antisymm
  next =>
    have e := Finset.mem_add.mp C.2.choose_spec.1
    have v := e.choose_spec.2
    rw [<- C.2.choose_spec.2, <- v.choose_spec.2, map_add]
    exact add_le_add (A.1 _ e.choose_spec.1) (B.1 _ v.choose_spec.1)
  next =>
    have bound := C.1 _ (Finset.add_mem_add A.2.choose_spec.1 B.2.choose_spec.1)
    rwa [map_add, A.2.choose_spec.2, B.2.choose_spec.2] at bound

omit [DecidableEq E] in
private theorem peak_hull {s t : Finset E} (hs : s.Nonempty) (ht : t.Nonempty)
    (sub : Set.Subset (s : Set E) (convexHull Real (t : Set E)))
    (p : LinearMap (RingHom.id Real) E Real) :
    peak s p <= peak t p := by
  let C : Set E := fun x => p x <= peak t p
  have conv : Convex Real C := by
    intro x hx y hy a b ha hb hab
    change p (HSMul.hSMul a x + HSMul.hSMul b y) <= peak t p
    rw [map_add, p.map_smul, p.map_smul, smul_eq_mul, smul_eq_mul]
    have h := add_le_add (mul_le_mul_of_nonneg_left (show p x <= peak t p from hx) ha)
      (mul_le_mul_of_nonneg_left (show p y <= peak t p from hy) hb)
    rwa [<- add_mul, hab, one_mul] at h
  have small : Set.Subset (t : Set E) C := fun x hx => (peak_spec t ht p).1 x hx
  have a := (peak_spec s hs p).2
  rw [<- a.choose_spec.2]
  exact convexHull_min small conv (sub a.choose_spec.1)

private theorem width_sum (fin : forall x, Integrable (fun w => l w x) m)
    (k : Real) {s t : Finset E} (hs : s.Nonempty) (ht : t.Nonempty) :
    width m l k (s+t) = width m l k s + width m l k t := by
  simp only [width, peak_sum hs ht]
  rw [integral_add (peak_integrable m l fin s) (peak_integrable m l fin t), mul_add]

omit [DecidableEq E] in
private theorem width_hull (fin : forall x, Integrable (fun w => l w x) m)
    (hk : 0 <= k) {s t : Finset E} (hs : s.Nonempty) (ht : t.Nonempty)
    (sub : Set.Subset (s : Set E) (convexHull Real (t : Set E))) :
    width m l k s <= width m l k t :=
  mul_le_mul_of_nonneg_left
    (integral_mono (peak_integrable m l fin s) (peak_integrable m l fin t)
      (fun w => peak_hull hs ht sub (l w))) hk

private theorem peak_flip {s : Finset E} (hs : s.Nonempty)
    (p : LinearMap (RingHom.id Real) E Real) :
    peak s (-p) = peak (-s) p := by
  have A := peak_spec s hs (-p)
  have B := peak_spec (-s) hs.neg p
  apply le_antisymm
  next =>
    have e := B.1 _ (Finset.mem_neg.mpr (Exists.intro _ (And.intro A.2.choose_spec.1 rfl)))
    rw [map_neg] at e
    rw [<- A.2.choose_spec.2]
    exact e
  next =>
    have e := Finset.mem_neg.mp B.2.choose_spec.1
    rw [<- B.2.choose_spec.2, <- e.choose_spec.2, map_neg]
    exact A.1 _ e.choose_spec.1

/-- Half the sum of the two support averages in opposite directions.
    No invariance of the direction law is assumed. -/
def symmetricWidth (k : Real) (s : Finset E) : Real :=
  (width m l k s + width m (fun w => -(l w)) k s) / 2

private theorem symmetric_triangle
    (seg : forall v, width m l k (insert 0 {v}) = Norm.norm v) (x y z : E) :
    symmetricWidth m l k (tripleSet x y z) = (dist x y + dist y z + dist z x) / 2 := by
  have fin := (segment_moments m l seg).1
  have ht (p q r : E) : (tripleSet p q r).Nonempty := Finset.insert_nonempty _ _
  have flip : width m (fun w => -(l w)) k (tripleSet x y z) =
      width m l k (tripleSet (-x) (-y) (-z)) := by
    simp only [width, peak_flip (ht x y z)]
    simp only [tripleSet, Finset.neg_insert, Finset.neg_singleton]
  have pair (v : E) : width m l k (insert v {0}) = Norm.norm v := by
    rw [Finset.pair_comm, seg]
  have ne (v : E) : (insert v {0} : Finset E).Nonempty := Finset.insert_nonempty _ _
  have h := Finset.add_nonempty.mpr (And.intro (ne (x-y)) (ne (y-z)))
  rw [symmetricWidth, flip, <- width_sum m l fin k (ht x y z) (ht (-x) (-y) (-z)),
    tripleSet_difference, width_sum m l fin k h (ne _), width_sum m l fin k (ne _) (ne _),
    pair, pair, pair, dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub]

/-- Exactly the same signed interval encloses the symmetrized
    projection average whenever segment lengths are calibrated. -/
theorem symmetricWidth_bracket (hk : 0 <= k)
    (seg : forall v, width m l k (insert 0 {v}) = Norm.norm v)
    {s : Finset E} (hs : s.Nonempty) {p q e : List (Prod E (Prod E E))}
    (h : TriangleBracket s p q e) :
    abs (symmetricWidth m l k s - (triangleBudget p - triangleBudget q)) <=
      triangleBudget e := by
  have fin := (segment_moments m l seg).1
  let l' := fun w => -(l w)
  have rev (x : E) : Integrable (fun w => l' w x) m := (fin x).neg
  have add (a b : Finset E) (ha : a.Nonempty) (hb : b.Nonempty) :
      symmetricWidth m l k (a+b) = symmetricWidth m l k a + symmetricWidth m l k b := by
    unfold symmetricWidth
    rw [width_sum m l fin k ha hb, width_sum m l' rev k ha hb]
    unfold l'
    ring
  have tri (ts : List (Prod E (Prod E E))) :
      symmetricWidth m l k (triangleSum ts) = triangleBudget ts := by
    induction ts with
    | nil =>
      have t := symmetric_triangle m l seg 0 0 0
      simp only [tripleSet, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
        dist_self, add_zero, zero_div] at t
      exact t
    | cons u ts ih =>
      let x := u.1
      let y := u.2.1
      let z := u.2.2
      change symmetricWidth m l k (triangleSum ts + tripleSet x y z) =
        (dist x y + dist y z + dist z x)/2 + triangleBudget ts
      have ne : (tripleSet x y z).Nonempty := Finset.insert_nonempty _ _
      rw [add _ _ (triangleSum_nonempty ts) ne, ih, symmetric_triangle m l seg, add_comm]
  refine h.estimate hs (symmetricWidth m l k) ?_ tri ?_
  next =>
    intro a b ha hb sub
    exact div_le_div_of_nonneg_right (add_le_add (width_hull m l fin hk ha hb sub)
      (width_hull m l' rev hk ha hb sub)) (by linarith)
  next =>
    intro a ha t
    rw [add _ _ ha (triangleSum_nonempty t), tri]

/-- No invariance of the direction law is needed. Once the finite
    containments are available, both quantities are enclosed by the
    same interval with exactly the same error budget. -/
theorem IsSpectralSystem.reader_eq_symmetricWidth
    {b : Subtype (@IsSiteSet E) -> Real}
    {Q : forall t : Subtype (@IsSiteSet E), RingHom (Classes.{u, max v u, w} t.val F) NNReal}
    (H : IsSpectralSystem b Q) (size : Fintype.card L = 2) (hk : 0 <= k)
    (seg : forall v, width m l k (insert 0 {v}) = Norm.norm v)
    {s : Finset E} (hs : s.Nonempty) (approx : TriangleApprox s) :
    readerCost b Q L s = symmetricWidth m l k s := by
  have bound (r : Real) (hr : 0 < r) :
      abs (readerCost b Q L s - symmetricWidth m l k s) <= 2*r := by
    have a0 := approx r hr
    have h := a0.choose_spec.choose_spec.choose_spec
    have t := abs_le.mp (H.reader_bracket L size hs h.1)
    have w := abs_le.mp (symmetricWidth_bracket m l hk seg hs h.1)
    apply abs_le.mpr
    constructor <;> linarith only [t.1, t.2, w.1, w.2, h.2]
  by_contra hne
  have pos := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith only [pos, bound _ (div_pos pos (show (0 : Real) < 3 by linarith))]

/-- Reduction on a convex chart to geometric triangle approximation
    in the model space and segment calibration of the projection law.
    Both signs of each projection are included with equal weight. -/
theorem IsSpectralSystem.reader_chart_of_approx {Z : Type u} [MetricSpace Z] [DecidableEq Z]
    {b : Subtype (@IsSiteSet Z) -> Real}
    {Q : forall t : Subtype (@IsSiteSet Z), RingHom (Classes.{u, max v u, w} t.val F) NNReal}
    (H : IsSpectralSystem b Q) (size : Fintype.card L = 2) (hk : 0 <= k)
    (seg : forall v, width m l k (insert 0 {v}) = Norm.norm v)
    (dense : forall t : Finset E, t.Nonempty -> TriangleApprox t)
    (g : E -> Z) {V : Set E} (hd : Convex Real V) (zero : interior V 0)
    (iso : forall x, V x -> forall y, V y -> dist (g x) (g y) = dist x y)
    {s : Finset E} (hs : s.Nonempty) (sub : Set.Subset (s : Set E) V)
    (origin : convexHull Real (s : Set E) 0) :
    readerCost b Q L (s.image g) = symmetricWidth m l k s := by
  have left : MeasurableEmbedding (@Sum.inl U U) :=
    MeasurableEmbedding.mk Sum.inl_injective measurable_inl (fun _ h => h.inl_image)
  have right : MeasurableEmbedding (@Sum.inr U U) :=
    MeasurableEmbedding.mk Sum.inr_injective measurable_inr (fun _ h => h.inr_image)
  let M := m.map (@Sum.inl U U) + m.map (@Sum.inr U U)
  let p := Sum.elim l (fun w => -(l w))
  have fin := (segment_moments m l seg).1
  have bridge (t : Finset E) : width M p (k/2) t = symmetricWidth m l k t := by
    let a := fun u => peak t (p u)
    have li : Integrable a (m.map (@Sum.inl U U)) :=
      left.integrable_map_iff.mpr (peak_integrable m l fin t)
    have ri : Integrable a (m.map (@Sum.inr U U)) :=
      right.integrable_map_iff.mpr (peak_integrable m (fun w => -(l w)) (fun v => (fin v).neg) t)
    change k/2 * integral M a = _
    unfold M
    rw [integral_add_measure li ri, left.integral_map a, right.integral_map a]
    simp only [a, p, Sum.elim_inl, Sum.elim_inr, symmetricWidth, width]
    ring
  rw [<- bridge]
  refine H.reader_eq_width_of_flat L size M p (div_nonneg hk (by linarith)) g hd zero iso
    ?_ s hs sub origin
  intro c R G _ t ht
  rw [bridge]
  exact G.reader_eq_symmetricWidth L m l size hk seg ht (dense _ ht)

end Width

end TensorGeometry.Classes

end
