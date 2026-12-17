/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CopyPrices

/-!
# Finite comparison of radial reader placements

For each new point choose its own auxiliary set inside the original
hull. The old readers remain available throughout the telescope.
This is the finite insertion step in the first variation argument
of Arithmetic tensor geometry, Theorem 4.2.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w t

variable {X : Type u} [MetricSpace X] [DecidableEq X] {F : Type w} [Field F]
    {a : Subtype (@IsSiteSet X) -> Real}
    {P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal}
    (L : Type v) [Fintype L] [Nonempty L]
    {Y : Type t} [NormedAddCommGroup Y] [NormedSpace Real Y]

/-- Simultaneous insertion, with one auxiliary set per index. Images
    may have coincidences and the auxiliary sets may overlap. -/
theorem IsSpectralSystem.hull_telescope {I : Type*} (H : IsSpectralSystem a P)
    {s : Finset X} (hs : s.Nonempty) (g : Y -> X) {D V : Set Y} (hd : Convex Real D)
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)
    (sub : Set.Subset V D) (fixed : forall x, V x -> Membership.mem s (g x))
    (z : I -> X) (T : I -> Finset X) (r : Finset I) (hr : r.Nonempty)
    (ne : forall i, Membership.mem r i -> (T i).Nonempty)
    (inside : forall i, Membership.mem r i -> forall p, Membership.mem (T i) p ->
      Exists fun y => And (convexHull Real V y) (g y = p)) :
    readerCost a P L (r.image z) - readerCost a P L s <=
      r.sum fun i => readerCost a P L (insert (z i) (T i)) - readerCost a P L (T i) := by
  classical
  have keep := H.reader_mono L (hr.image z)
    (show r.image z <= Union.union (r.image z) s from Finset.subset_union_left)
  refine le_trans (sub_le_sub keep (le_refl (readerCost a P L s))) ?_
  clear keep hr
  induction r using Finset.induction with
  | empty => simp
  | insert i r hi ih =>
    have k : forall j, Membership.mem r j -> Membership.mem (insert i r) j :=
      fun _ h => Finset.mem_insert_of_mem h
    have old := ih (fun j h => ne j (k j h)) (fun j h => inside j (k j h))
    let A := Union.union (r.image z) s
    have sup : s <= A := Finset.subset_union_right
    have active : A.Nonempty := Exists.intro _ (Finset.mem_of_subset sup hs.choose_spec)
    have step := H.hull_increment_le L active (ne i (Finset.mem_insert_self _ _))
      g hd iso sub (fun x hx => Finset.mem_of_subset sup (fixed x hx))
      (inside i (Finset.mem_insert_self _ _)) {z i}
    rw [Finset.singleton_union, Finset.singleton_union] at step
    unfold A at step
    rw [Finset.image_insert, Finset.insert_union, Finset.sum_insert hi]
    linarith only [old, step]

/-- A ray of finite reader configurations. -/
def radialSites (g : Y -> X) (s : Finset Y) (t : Real) : Finset X :=
  s.image (fun v => g (HSMul.hSMul t v))

/-- Nearby readers about one point on the ray. Parameter r is the
    coefficient of the displacement from v to another original vector. -/
def nearSites (g : Y -> X) (s : Finset Y) (t r : Real) (v : Y) : Finset X :=
  s.image (fun u => g (HSMul.hSMul t v + HSMul.hSMul r (u-v)))

/-- All nearby points have the same scale. No separation or
    injectivity is required of the maps to the reader sets. -/
theorem IsSpectralSystem.radial_step (H : IsSpectralSystem a P)
    (g : Y -> X) {D : Set Y} (hd : Convex Real D)
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)
    (s : Finset Y) (hs : s.Nonempty) {t : Real}
    (ht : 0 < t) (sub : forall v, Membership.mem s v -> D (HSMul.hSMul t v))
    (h r : Real) (hh : 0 <= h*r) (hr : h*r <= t) :
    readerCost a P L (radialSites g s (t+h)) - readerCost a P L (radialSites g s t) <=
      s.sum fun v =>
        readerCost a P L (insert (g (HSMul.hSMul (t+h) v)) (nearSites g s t (h*r) v)) -
        readerCost a P L (nearSites g s t (h*r) v) := by
  let V : Set Y := fun y => Exists fun v => Membership.mem s v /\ HSMul.hSMul t v = y
  have point (v : Y) (hv : Membership.mem s v) :
      convexHull Real V (HSMul.hSMul t v) :=
    subset_convexHull Real V (Exists.intro v (And.intro hv rfl))
  have inc : Set.Subset V D := by
    intro y hy
    rw [<- hy.choose_spec.2]
    exact sub _ hy.choose_spec.1
  have fixed (x : Y) (hx : V x) : Membership.mem (radialSites g s t) (g x) :=
    Finset.mem_image.mpr (Exists.intro hx.choose
      (And.intro hx.choose_spec.1 (congrArg g hx.choose_spec.2)))
  apply H.hull_telescope L (hs.image _) g hd iso inc fixed _ _ s hs
  next => exact fun _ _ => hs.image _
  next =>
    intro v hv p hp
    have a := Finset.mem_image.mp hp
    let u := a.choose
    refine Exists.intro _ (And.intro ?_ a.choose_spec.2)
    let b := h*r/t
    have hb : 0 <= b := div_nonneg hh ht.le
    have hb' : b <= 1 := (div_le_one ht).mpr hr
    have eq : h*r = b*t := (div_eq_iff ht.ne').mp (show h*r/t = b from rfl)
    have k := convex_convexHull Real V (point v hv) (point u a.choose_spec.1)
      (sub_nonneg.mpr hb') hb (sub_add_cancel _ _)
    rw [sub_smul, one_smul, smul_smul, smul_smul, <- eq] at k
    change convexHull Real V (HSMul.hSMul t v + HSMul.hSMul (h*r) (u-v))
    rw [smul_sub, <- add_sub_assoc, add_sub_right_comm]
    exact k

private theorem constant_diagonal {I : Type u} [Nonempty I]
    (F : Type w) [Field F] : Not (diagonal I F L = 0) := by
  classical
  let i := Classical.arbitrary I
  let e := Classical.arbitrary L
  intro hz
  have h := congrFun hz (fun _ => e)
  have same (j : L) : (fun _ : I => j) = (fun _ => e) <-> j = e :=
    Iff.intro (fun h => congrFun h i) (fun h => by rw [h])
  simp [diagonal, same] at h

private theorem radial_value {I : Type u} [Fintype I] (H : IsSpectralSystem a P)
    (g : Y -> X) {s : Finset Y} (hs : s.Nonempty) (t : Real) (e : Equiv I s) :
    readerCost a P L (radialSites g s t) =
      spaceValue a P (fun v : I => g (HSMul.hSMul t (e v).val)) (diagonal I F L) := by
  let : Nonempty I := Nonempty.intro (e.symm (Subtype.mk hs.choose hs.choose_spec))
  symm
  refine H.diagonal_eq L (fun v : I => g (HSMul.hSMul t (e v).val)) _ ?_
  intro p
  rw [radialSites, Finset.mem_image]
  exact Iff.intro
    (fun k => Exists.intro (e.symm (Subtype.mk k.choose k.choose_spec.1))
      (by rw [Equiv.apply_symm_apply]; exact k.choose_spec.2))
    (fun k => Exists.intro (e k.choose).val (And.intro (e k.choose).property k.choose_spec))

omit [DecidableEq X] in
private theorem ray_dist (g : Y -> X) {D : Set Y}
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)
    (v : Y) {t b : Real} (ht : D (HSMul.hSMul t v)) (hb : D (HSMul.hSMul b v)) :
    dist (g (HSMul.hSMul t v)) (g (HSMul.hSMul b v)) = abs (t-b) * Norm.norm v := by
  rw [iso _ ht _ hb, dist_eq_norm_sub, <- sub_smul, norm_smul, Real.norm_eq_abs]

/-- The radial ratio is nondecreasing. Only the two configurations
    and the origin need to lie in the isometric region. -/
theorem IsSpectralSystem.radial_ratio (H : IsSpectralSystem a P)
    (g : Y -> X) {D : Set Y}
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)
    {s : Finset Y} (hs : s.Nonempty) (zero : D 0) {t b : Real}
    (small : forall v, Membership.mem s v -> D (HSMul.hSMul t v))
    (large : forall v, Membership.mem s v -> D (HSMul.hSMul b v))
    (ht : 0 <= t) (tb : t <= b) (hb : 0 < b) :
    b * readerCost a P L (radialSites g s t) <=
      t * readerCost a P L (radialSites g s b) := by
  let I := ULift.{u} (Fin (Fintype.card s))
  let q : Equiv I s := Equiv.ulift.trans (Fintype.equivFin s).symm
  let : Nonempty I := Nonempty.intro (q.symm (Subtype.mk hs.choose hs.choose_spec))
  have nz := constant_diagonal (I := I) L F
  let x := fun (r : Real) (v : I) => g (HSMul.hSMul r (q v).val)
  have e (v : I) : D (HSMul.hSMul (0 : Real) (q v).val) := by simpa using zero
  have k := H.price_single (g 0) (diagonal I F L) nz
  rw [spacePrice, ite_eq_right nz, WithBot.coe_inj] at k
  have c : spaceValue a P (x 0) (diagonal I F L) = 0 := by simpa [x] using k
  have eq : t = t/b*b := (div_eq_iff hb.ne').mp rfl
  have p := H.segment (diagonal I F L) nz (x b) (x 0) (x t)
    (div_nonneg ht hb.le) ((div_le_one hb).mpr tb)
  have l : spaceValue a P (x t) (diagonal I F L) <=
      t/b * spaceValue a P (x b) (diagonal I F L) +
        (1-t/b) * spaceValue a P (x 0) (diagonal I F L) := by
    apply p
    next =>
      intro v
      unfold x
      rw [ray_dist g iso _ (small _ (q v).property) (large _ (q v).property),
        ray_dist g iso _ (large _ (q v).property) (e v), sub_zero, abs_of_pos hb,
        abs_of_nonpos (sub_nonpos.mpr tb), <- mul_assoc, sub_mul, one_mul, <- eq, neg_sub]
    next =>
      intro v
      unfold x
      rw [ray_dist g iso _ (small _ (q v).property) (e v),
        ray_dist g iso _ (large _ (q v).property) (e v), sub_zero, sub_zero,
        abs_of_nonneg ht, abs_of_pos hb, <- mul_assoc, <- eq]
  rw [c, mul_zero, add_zero] at l
  rw [radial_value L H g hs t q, radial_value L H g hs b q]
  have q := mul_le_mul_of_nonneg_left l hb.le
  rw [<- mul_assoc, mul_comm b (t/b), <- eq] at q
  exact q

/-- Transport controls the outer endpoint even though the tangent
    formula is assumed only at interior points. -/
theorem IsSpectralSystem.radial_transport (H : IsSpectralSystem a P)
    (g : Y -> X) {D : Set Y}
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)
    {s : Finset Y} (hs : s.Nonempty) {t b : Real}
    (small : forall v, Membership.mem s v -> D (HSMul.hSMul t v))
    (large : forall v, Membership.mem s v -> D (HSMul.hSMul b v)) :
    abs (readerCost a P L (radialSites g s t) - readerCost a P L (radialSites g s b)) <=
      abs (t-b) * Finset.univ.sum (fun v : s =>
        Norm.norm v.val * (Real.log (Fintype.card L) / Real.log 2)) := by
  let I := ULift.{u} (Fin (Fintype.card s))
  let q : Equiv I s := Equiv.ulift.trans (Fintype.equivFin s).symm
  let : Nonempty I := Nonempty.intro (q.symm (Subtype.mk hs.choose hs.choose_spec))
  rw [radial_value L H g hs t q, radial_value L H g hs b q, Finset.mul_sum]
  refine (H.transport _ (constant_diagonal L F) _ _).trans_eq ?_
  refine Fintype.sum_equiv q _ _ fun v => ?_
  rw [ray_dist g iso _ (small _ (q v).property) (large _ (q v).property), mul_assoc]

open Filter

/-- The quotient for moving one reader, measured against the whole
    nearby set. It keeps both prices before division by h. -/
def readerQuotient (a : Subtype (@IsSiteSet X) -> Real)
    (P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal)
    (g : Y -> X) (s : Finset Y) (t r : Real) (v : Y) (h : Real) : Real :=
  (readerCost a P L (insert (g (HSMul.hSMul (t+h) v)) (nearSites g s t (h*r) v)) -
    readerCost a P L (nearSites g s t (h*r) v)) / h

private theorem right_interval {b : Real} (hb : 0 < b) :
    Filter.Eventually (fun h : Real => 0 < h /\ h < b) (nhdsWithin 0 (Set.Ioi 0)) := by
  exact Filter.Eventually.and
    (eventually_mem_set.mpr (self_mem_nhdsWithin (a := (0 : Real)) (s := Set.Ioi 0)))
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)))

/-- No uniformity in r is needed. At each fixed r the finitely many
    limits of insertion quotients bound the radial ratio. -/
theorem IsSpectralSystem.radial_le_limits (H : IsSpectralSystem a P)
    (g : Y -> X) {D : Set Y} (hd : Convex Real D)
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)
    {s : Finset Y} (hs : s.Nonempty) (zero : D 0)
    (rays : forall b : Real, 0 < b -> b <= 1 ->
      forall v, Membership.mem s v -> D (HSMul.hSMul b v))
    {t r : Real} (ht : 0 < t) (ht' : t < 1) (hr : 0 < r) (u : Y -> Real)
    (lim : forall v, Membership.mem s v ->
      Tendsto (readerQuotient L a P g s t r v)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (u v))) :
    readerCost a P L (radialSites g s t) <= t * s.sum u := by
  apply ge_of_tendsto ((tendsto_finsetSum s lim).const_mul t)
  have b := right_interval (lt_min (sub_pos.mpr ht') (div_pos ht hr))
  refine b.mono ?_
  intro h hh
  have small := rays t ht ht'.le
  have plus : t+h <= 1 := by linarith only [(lt_min_iff.mp hh.2).1]
  have mul : h*r <= t := by
    have w := mul_le_mul_of_nonneg_right (lt_min_iff.mp hh.2).2.le hr.le
    rwa [<- (div_eq_iff hr.ne').mp (show t/r = t/r from rfl)] at w
  have inc := H.radial_step L g hd iso s hs ht small h r (mul_nonneg hh.1.le hr.le) mul
  have ratio := H.radial_ratio L g iso hs zero small (rays _ (add_pos ht hh.1) plus)
    ht.le (le_add_of_nonneg_right hh.1.le) (add_pos ht hh.1)
  simp only [readerQuotient, div_eq_mul_inv, <- Finset.sum_mul]
  rw [<- mul_assoc, <- div_eq_mul_inv]
  apply le_of_mul_le_mul_right _ hh.1
  rw [<- (div_eq_iff hh.1.ne').mp rfl]
  linarith only [ratio, mul_le_mul_of_nonneg_left inc ht.le]

/-- Transfer a tangent value at the origin and a quantitative bound
    on the local limits to the full configuration. The auxiliary scale
    goes to infinity only after the displacement has gone to zero.
    No rate of convergence for either family of tangent limits is used. -/
theorem IsSpectralSystem.radial_eq_of_limits (H : IsSpectralSystem a P)
    (g : Y -> X) {D : Set Y} (hd : Convex Real D)
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)
    {s : Finset Y} (hs : s.Nonempty) (zero : D 0)
    (rays : forall b : Real, 0 < b -> b <= 1 ->
      forall v, Membership.mem s v -> D (HSMul.hSMul b v))
    (W K : Real)
    (base : Tendsto (fun h : Real => readerCost a P L (radialSites g s h) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds W))
    (lim : forall t : Real, 0 < t -> t < 1 -> forall r : Real, 0 < r ->
      Exists fun u : Y -> Real => s.sum u <= W + K/r /\
        forall v, Membership.mem s v ->
          Tendsto (readerQuotient L a P g s t r v)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (u v))) :
    readerCost a P L (radialSites g s 1) = W := by
  let C := fun r => readerCost a P L (radialSites g s r)
  have interior (t : Real) (ht : 0 < t) (ht' : t < 1) : C t <= t*W := by
    have vanish : Tendsto (fun r : Real => K / r) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have total := (vanish.const_add W).const_mul t
    rw [add_zero] at total
    apply ge_of_tendsto total
    refine (eventually_gt_atTop (0 : Real)).mono ?_
    intro r hr
    have k := lim t ht ht' r hr
    exact (H.radial_le_limits L g hd iso hs zero rays ht ht' hr k.choose
      k.choose_spec.2).trans (mul_le_mul_of_nonneg_left k.choose_spec.1 ht.le)
  have one := rays 1 zero_lt_one le_rfl
  have close := right_interval (b := 1) zero_lt_one
  apply le_antisymm
  next =>
    let J := Finset.univ.sum (fun v : s =>
      Norm.norm v.val * (Real.log (Fintype.card L) / Real.log 2))
    have near : Tendsto (fun h : Real => h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have bound := ((near.const_sub 1).mul_const W).add (near.mul_const J)
    rw [sub_zero, one_mul, zero_mul, add_zero] at bound
    apply ge_of_tendsto bound
    refine close.mono ?_
    intro h hh
    have small := sub_pos.mpr hh.2
    have lt : 1-h < 1 := sub_lt_self _ hh.1
    have step := H.radial_transport L g iso hs one (rays _ small lt.le)
    rw [sub_sub_cancel, abs_of_pos hh.1] at step
    have upper : C 1 - C (1-h) <= h * J := (le_abs_self _).trans step
    change C 1 <= (1-h)*W + h*J
    linarith only [upper, interior _ small lt]
  next =>
    apply le_of_tendsto base
    refine close.mono ?_
    intro h hh
    have q := H.radial_ratio L g iso hs zero (rays h hh.1 hh.2.le) one hh.1.le
      hh.2.le zero_lt_one
    rw [one_mul, mul_comm] at q
    apply le_of_mul_le_mul_right _ hh.1
    exact ((div_eq_iff hh.1.ne').mp rfl).symm.trans_le q

end TensorGeometry.Classes

end
