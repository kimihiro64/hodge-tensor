/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Homogenization
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TangentWidth

/-!
# A spectral system on the tangent space of an isometric chart

All finite arrays see the same system. Along each ray the normalized
value has a finite infimum, and the table of limits on each site set
is spectral by compactness. Only a neighborhood of zero is required.
The ambient metric space need not have any linear structure.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open Filter

universe u v w

variable {K : Type u} [Fintype K] [Nonempty K] {F : Type w} [Field F]

/-- Compactness for a family represented only at sufficiently small
    positive scales. The same scale and point work for all entries. -/
theorem exists_table_right (Z : Real -> Presentation.{u, v, w} K F -> Real)
    (rep : Filter.Eventually (fun h => Exists fun r : Real =>
      Exists fun f : RingHom (Classes.{u, v, w} K F) NNReal =>
        And (0 <= r) (And (Monotone f) (forall R, Z h R = bitPrice f r (ofRep R))))
      (nhdsWithin 0 (Set.Ioi 0)))
    (conv : forall R, Exists fun y : Real =>
      Tendsto (fun h => Z h R) (nhdsWithin 0 (Set.Ioi 0)) (nhds y)) :
    Exists fun r : Real => Exists fun f : RingHom (Classes.{u, v, w} K F) NNReal =>
      And (0 <= r) (And (Monotone f) (forall R, Tendsto (fun h => Z h R)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (bitPrice f r (ofRep R))))) := by
  classical
  let good := fun h => Exists fun r : Real =>
    Exists fun f : RingHom (Classes.{u, v, w} K F) NNReal =>
      And (0 <= r) (And (Monotone f) (forall R, Z h R = bitPrice f r (ofRep R)))
  let d := fun t : Real => if good (Inv.inv t) then Inv.inv t else rep.exists.choose
  have ok (t : Real) : good (d t) := by
    unfold d
    split
    next p => exact p
    next => exact rep.exists.choose_spec
  have lim : Tendsto d atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    have e : Tendsto (fun t : Real => Inv.inv t) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_inv_atTop_nhdsGT_zero
    refine e.congr' ((e.eventually rep).mono ?_)
    intro t ht
    exact (ite_eq_left (show good (Inv.inv t) from ht)).symm
  have a := exists_table_limit (fun t => Z (d t)) (fun t _ => ok t) (fun R =>
    Exists.intro _ ((conv R).choose_spec.comp lim))
  have b := a.choose_spec.choose_spec
  refine Exists.intro _ (Exists.intro _ (And.intro b.1 (And.intro b.2.1 ?_)))
  intro R
  have e := (conv R).choose_spec
  rw [<- tendsto_nhds_unique (e.comp lim) (b.2.2 R)]
  exact e

variable {X Y : Type u} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace Real Y]
    {a : Subtype (@IsSiteSet X) -> Real}
    {P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal}
    {I J : Type u} [Fintype I] [Fintype J] {A : I -> Type v} [forall i, Fintype (A i)]
    {D : Set Y} (g : Y -> X)
    (iso : forall x, D x -> forall y, D y -> dist (g x) (g y) = dist x y)

omit [Fintype I] in
private theorem near_chart [Finite I] (zero : interior D 0) (x : I -> Y) :
    Filter.Eventually (fun h : Real => 0 < h /\ forall i, D (HSMul.hSMul h (x i)))
      (nhdsWithin 0 (Set.Ioi 0)) := by
  refine Filter.Eventually.and
    (eventually_mem_set.mpr (self_mem_nhdsWithin (a := (0 : Real)) (s := Set.Ioi 0))) ?_
  refine eventually_all.mpr fun i => ?_
  have id0 : Tendsto (fun h : Real => h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have line := id0.smul_const (x i)
  rw [zero_smul] at line
  exact line.eventually (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp zero))

/-- The real price in a chart divided by the displacement parameter. -/
def chartSlope (a : Subtype (@IsSiteSet X) -> Real)
    (P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal)
    (x : I -> Y) (T : Tensor F A) (h : Real) : Real :=
  spaceValue a P (fun i => g (HSMul.hSMul h (x i))) T / h

include iso in
private theorem chart_distance (v : Y) {s t : Real}
    (hs : D (HSMul.hSMul s v)) (ht : D (HSMul.hSMul t v)) :
    dist (g (HSMul.hSMul s v)) (g (HSMul.hSMul t v)) = abs (s-t) * Norm.norm v := by
  rw [iso _ hs _ ht, dist_eq_norm_sub, <- sub_smul, norm_smul, Real.norm_eq_abs]

include iso in
private theorem slope_mono (H : IsSpectralSystem a P) (origin : D 0)
    (x : I -> Y) (T : Tensor F A) (nz : Not (T = 0)) {s t : Real}
    (hs : 0 < s) (st : s <= t) (l : forall i, D (HSMul.hSMul s (x i)))
    (r : forall i, D (HSMul.hSMul t (x i))) :
    chartSlope g a P x T s <= chartSlope g a P x T t := by
  let p := fun (b : Real) (i : I) => g (HSMul.hSMul b (x i))
  have ht := hs.trans_le st
  have z := H.price_single (g 0) T nz
  rw [spacePrice, ite_eq_right nz, WithBot.coe_inj] at z
  have zero (i : I) : D (HSMul.hSMul (0 : Real) (x i)) := by simpa using origin
  have w : spaceValue a P (p 0) T = 0 := by simpa [p] using z
  have eq : s = s/t*t := (div_eq_iff ht.ne').mp rfl
  have comp : spaceValue a P (p s) T <= s/t * spaceValue a P (p t) T +
      (1-s/t) * spaceValue a P (p 0) T := by
    refine H.segment T nz _ _ _ (div_nonneg hs.le ht.le) ((div_le_one ht).mpr st) ?_ ?_
    next =>
      intro i
      unfold p
      rw [chart_distance g iso _ (l i) (r i), chart_distance g iso _ (r i) (zero i),
        sub_zero, abs_of_pos ht, abs_of_nonpos (sub_nonpos.mpr st), <- mul_assoc,
        sub_mul, one_mul, <- eq, neg_sub]
    next =>
      intro i
      unfold p
      rw [chart_distance g iso _ (l i) (zero i), chart_distance g iso _ (r i) (zero i),
        sub_zero, sub_zero, abs_of_pos hs, abs_of_pos ht, <- mul_assoc, <- eq]
  rw [w, mul_zero, add_zero] at comp
  change spaceValue a P (p s) T / s <= spaceValue a P (p t) T / t
  apply le_of_mul_le_mul_right _ hs
  rw [<- (div_eq_iff hs.ne').mp (show spaceValue a P (p s) T / s = _ from rfl),
    div_mul_eq_mul_div, mul_comm _ s, <- div_mul_eq_mul_div]
  exact comp

include iso in
/-- The small positive slopes of a nonzero tensor have a finite
    limit. The infimum ranges only over placements in the chart. -/
theorem IsSpectralSystem.slope_limit (H : IsSpectralSystem a P) (zero : interior D 0)
    (x : I -> Y) (T : Tensor F A) (nz : Not (T = 0)) :
    Exists fun y : Real => Tendsto (chartSlope g a P x T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
  let ok := fun h : Real => 0 < h /\ forall i, D (HSMul.hSMul h (x i))
  let f := chartSlope g a P x T
  let S : Set Real := fun y => Exists fun h => ok h /\ y = f h
  have small : Filter.Eventually ok (nhdsWithin 0 (Set.Ioi 0)) := near_chart zero x
  have ne : S.Nonempty := Exists.intro _ (Exists.intro _ (And.intro small.exists.choose_spec rfl))
  have lb : BddBelow S := by
    refine Exists.intro (-(rayBound A x)) ?_
    intro y hy
    have r := hy.choose_spec.1
    let h := hy.choose
    let p := fun i => g (HSMul.hSMul h (x i))
    have eq (i : I) : dist (p i) (g 0) = h * Norm.norm (x i) := by
      unfold p
      rw [iso _ (r.2 i) 0 (interior_subset zero), dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos r.1]
    have u := H.bound T nz p (g 0)
    simp only [eq, mul_assoc, <- Finset.mul_sum] at u
    have v : -(h * rayBound A x) <= spaceValue a P p T := (abs_le.mp u).1
    rw [hy.choose_spec.2]
    change -(rayBound A x) <= spaceValue a P p T / h
    apply le_of_mul_le_mul_right _ r.1
    have cancel : spaceValue a P p T / h * h = spaceValue a P p T :=
      ((div_eq_iff r.1.ne').mp rfl).symm
    rw [cancel, neg_mul, mul_comm _ h]
    exact v
  have gl := isGLB_csInf ne lb
  refine Exists.intro (sInf S) (tendsto_order.mpr (And.intro ?_ ?_))
  next =>
    intro b hb
    exact small.mono fun h hh => hb.trans_le (gl.1 (Exists.intro h (And.intro hh rfl)))
  next =>
    intro b hb
    have e : Exists fun t => ok t /\ f t < b := by
      by_contra no
      apply hb.not_ge
      apply gl.2
      intro y hy
      rw [hy.choose_spec.2]
      exact le_of_not_gt fun u => no (Exists.intro _ (And.intro hy.choose_spec.1 u))
    have near : Filter.Eventually (fun h : Real => h < e.choose) (nhdsWithin 0 (Set.Ioi 0)) :=
      eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds e.choose_spec.1.1))
    exact (small.and near).mono fun _ ht =>
      lt_of_le_of_lt (slope_mono g iso H (interior_subset zero) x T nz ht.1.1 ht.2.le
        ht.1.2 e.choose_spec.1.2) e.choose_spec.2

omit [Nonempty K] in
private theorem rescale_bit (g : RingHom (Classes.{u, v, w} K F) NNReal)
    (d t : Real) (b : Classes.{u, v, w} K F) :
    bitPrice g (d/t) b = bitPrice g d b / t := by
  rw [bitPrice, bitPrice, div_right_comm d t, div_mul_eq_mul_div]

include iso in
private theorem chart_point (H : IsSpectralSystem a P)
    (s : Subtype (@IsSiteSet Y)) {t : Real} (ht : 0 < t)
    (inside : forall i : s.val, D (HSMul.hSMul t i.val)) :
    Exists fun r : Real => Exists fun f : RingHom (Classes.{u, max v u, w} s.val F) NNReal =>
      And (0 < r) (And (Monotone f)
        (And (forall R : Presentation.{u, max v u, w} s.val F,
          chartSlope g a P (fun i : s.val => i.val) R.coeff t = bitPrice f r (ofRep R))
          (forall i j : s.val, wireDist f r i j = dist i.val j.val))) := by
  have pair := (isSiteSet_iff s.val).mp s.property
  have d := pair.choose_spec.choose_spec
  let : Nonempty s.val := (Finset.card_pos.mp (Nat.zero_lt_one.trans s.property)).to_subtype
  let x := fun i : s.val => g (HSMul.hSMul t i.val)
  have metric (i j : s.val) : dist (x i) (x j) = t * dist i.val j.val := by
    unfold x
    rw [iso _ (inside i) _ (inside j), dist_eq_norm_sub, dist_eq_norm_sub i.val,
      <- smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have posd := (mul_pos ht d).trans_eq (metric pair.choose pair.choose_spec.choose).symm
  let : Nontrivial X := Nontrivial.mk (Exists.intro _ (Exists.intro _ (dist_pos.mp posd)))
  have e := exists_site_cover x
  let k := e.choose
  let y := e.choose_spec.choose
  have val (i : s.val) : (y i).val = x i := e.choose_spec.choose_spec i
  have wires (i j : s.val) :
      wireDist (P k) (a k) (y i) (y j) = t * dist i.val j.val := by
    rw [H.2.2.2, val, val, metric]
  let b := labelPrice (P k) (a k) (Set.range y)
  have pos : 0 < b := by
    have bound := wireDist_le_labelPrice (P k) (H.2.1 k) (H.1 k).le (Set.range y)
      (Exists.intro pair.choose rfl) (Exists.intro pair.choose_spec.choose rfl)
    rw [wires] at bound
    exact (mul_pos ht d).trans_le bound
  have m := exists_matches.{u, v, w, u} (P k) y (H.2.1 k) (H.1 k) pos
  refine Exists.intro (b/t) (Exists.intro m.choose (And.intro (div_pos pos ht)
    (And.intro m.choose_spec.1 (And.intro ?_ ?_))))
  next =>
    intro R
    change spaceValue a P x R.coeff / t = _
    rw [IsSpectralSystem.value_at.{u, max v u, w} H x R.coeff k y val, rescale_bit]
    exact congrArg (fun z : Real => z / t) (m.choose_spec.2 (ofRep R))
  next =>
    intro i j
    have eq : wireDist m.choose (b/t) i j = wireDist m.choose b i j / t :=
      rescale_bit _ _ _ _
    have old : wireDist (P k) (a k) (y i) (y j) = wireDist m.choose b i j :=
      m.choose_spec.wire (H.2.1 k) i j
    rw [eq, <- old, wires]
    exact (div_eq_iff ht.ne').mpr (mul_comm _ _)

include iso in
/-- A point on a given finite site set simultaneously realizes all
    limiting prices there. A positive distance forces a positive scale. -/
theorem IsSpectralSystem.tangent_point (H : IsSpectralSystem a P)
    (zero : interior D 0) (s : Subtype (@IsSiteSet Y)) :
    Exists fun r : Real => Exists fun f : RingHom (Classes.{u, max v u, w} s.val F) NNReal =>
      And (0 < r) (And (Monotone f)
        (And (forall R : Presentation.{u, max v u, w} s.val F,
          Tendsto (chartSlope g a P (fun i : s.val => i.val) R.coeff)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (bitPrice f r (ofRep R))))
          (forall i j : s.val, wireDist f r i j = dist i.val j.val))) := by
  let : Nonempty s.val := (Finset.card_pos.mp (Nat.zero_lt_one.trans s.property)).to_subtype
  let x := fun i : s.val => i.val
  let Z := fun (t : Real) (R : Presentation.{u, max v u, w} s.val F) =>
    chartSlope g a P x R.coeff t
  have small := near_chart zero x
  have rep (t : Real) (ht : 0 < t /\ forall i, D (HSMul.hSMul t (x i))) :=
    chart_point g iso H s ht.1 ht.2
  have conv (R : Presentation.{u, max v u, w} s.val F) :
      Exists fun y : Real => Tendsto (fun t => Z t R) (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
    by_cases h : R.coeff = 0
    case neg => exact IsSpectralSystem.slope_limit.{u, max v u, w} g iso H zero x R.coeff h
    have vanish := ofRep_zero R (fun i => congrFun h i)
    refine Exists.intro 0 ((tendsto_const_nhds (x := (0 : Real))).congr' (small.mono ?_))
    intro t ht
    have eq := (rep t ht).choose_spec.choose_spec.2.2.1 R
    rw [vanish, bitPrice_zero] at eq
    exact eq.symm
  have e := exists_table_right Z (small.mono (fun t ht => Exists.intro _ (Exists.intro _
    (And.intro (rep t ht).choose_spec.choose_spec.1.le
      (And.intro (rep t ht).choose_spec.choose_spec.2.1
        (rep t ht).choose_spec.choose_spec.2.2.1))))) conv
  let f := e.choose_spec.choose
  have b := e.choose_spec.choose_spec
  have wire (i j : s.val) : wireDist f e.choose i j = dist i.val j.val := by
    let R : Presentation.{u, max v u, w} s.val F :=
      { alphabet := _, coeff := shared F (fun z => Or (z = i) (z = j)) binaryZero.{max v u} }
    apply tendsto_nhds_unique (b.2.2 R)
    refine tendsto_const_nhds.congr' (small.mono ?_)
    intro t ht
    have h := (rep t ht).choose_spec.choose_spec.2.2
    exact (h.2 i j).symm.trans (h.1 R).symm
  have pair := (isSiteSet_iff s.val).mp s.property
  have pos : 0 < e.choose := by
    have l := (labelPrice_bounds f b.2.1 b.1
      (fun z => Or (z = pair.choose) (z = pair.choose_spec.choose))
      pair.choose (Or.inl rfl)).2
    exact pair.choose_spec.choose_spec.trans_le
      ((wire pair.choose pair.choose_spec.choose).ge.trans l)
  exact Exists.intro _ (Exists.intro f (And.intro pos (And.intro b.2.1
    (And.intro b.2.2 wire))))

open Classical in
private theorem regroup_slope (H : IsSpectralSystem a P) (T : Tensor F A) (y : I -> J)
    (x : J -> Y) :
    chartSlope g a P x (placed T y) = chartSlope g a P (fun i => x (y i)) T := by
  funext t
  let p := fun i => g (HSMul.hSMul t (x i))
  have eq : spaceValue a P p (placed T y) = spaceValue a P (fun i => p (y i)) T := by
    by_cases h : Nontrivial X
    case neg => rw [spaceValue_trivial h, spaceValue_trivial h]
    let : Nontrivial X := h
    have e := exists_site_cover p
    let z := e.choose_spec.choose
    have hz (j : J) : (z j).val = p j := e.choose_spec.choose_spec j
    rw [IsSpectralSystem.value_at.{u, max v u, w} H p (placed T y) e.choose z hz,
      H.value_at _ _ e.choose (fun i => z (y i)) (fun i => hz (y i))]
    exact congrArg (bitPrice (P e.choose) (a e.choose)) (regroup_atSites T y z)
  exact congrArg (fun z => z / t) eq

private theorem chart_through (H : IsSpectralSystem a P) (x : J -> Y)
    (f : RingHom (Classes.{u, max v u, w} J F) NNReal) (r : Real)
    (lim : forall R : Presentation.{u, max v u, w} J F,
      Filter.Tendsto (chartSlope g a P x R.coeff) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (bitPrice f r (ofRep R))))
    (T : Tensor F A) (y : I -> J) :
    Filter.Tendsto (chartSlope g a P (fun i => x (y i)) T) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (bitPrice f r (atSites T y))) := by
  classical
  let R : Presentation.{u, max v u, w} J F := { alphabet := _, coeff := placed T y }
  rw [<- regroup_slope g H T y x]
  exact lim R

include iso in
/-- One spectral system on the entire tangent space realizes all
    normalized price limits at once, including repeated positions. -/
theorem IsSpectralSystem.tangent_system (H : IsSpectralSystem a P) (zero : interior D 0) :
    Exists fun b : Subtype (@IsSiteSet Y) -> Real =>
      Exists fun Q : forall s : Subtype (@IsSiteSet Y),
          RingHom (Classes.{u, max v u, w} s.val F) NNReal =>
        And (IsSpectralSystem b Q)
          (forall {J : Type u} [Fintype J] {B : J -> Type v} [forall j, Fintype (B j)]
            (T : Tensor F B), Not (T = 0) -> forall x : J -> Y,
              Tendsto (chartSlope g a P x T) (nhdsWithin 0 (Set.Ioi 0))
                (nhds (spaceValue b Q x T))) := by
  let b := fun s => (H.tangent_point g iso zero s).choose
  let Q := fun s => (H.tangent_point g iso zero s).choose_spec.choose
  have data (s : Subtype (@IsSiteSet Y)) := (H.tangent_point g iso zero s).choose_spec.choose_spec
  have lim (s : Subtype (@IsSiteSet Y)) (R : Presentation.{u, max v u, w} s.val F) :
      Filter.Tendsto (chartSlope g a P (fun i : s.val => i.val) R.coeff) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (bitPrice (Q s) (b s) (ofRep R))) := (data s).2.2.1 R
  have coh : CoherentPrices (S := fun s : Subtype (@IsSiteSet Y) => (s.val : Type u))
      siteIncl b Q := by
    intro s d h z
    refine induction z ?_
    intro R
    have l := chart_through.{u, max v u, w} g H (fun i : d.val => i.val) (Q d) (b d)
      (lim d) R.coeff (siteIncl s d h)
    exact tendsto_nhds_unique l (lim s R)
  have G : IsSpectralSystem b Q := And.intro (fun s => (data s).1)
    (And.intro (fun s => (data s).2.1) (And.intro coh (fun s => (data s).2.2.2)))
  refine Exists.intro b (Exists.intro Q (And.intro G ?_))
  intro J hj B hb T nz x
  by_cases h : Nontrivial Y
  case neg =>
    have sub := not_nontrivial_iff_subsingleton.mp h
    have z := H.price_single (g 0) T nz
    rw [spacePrice, ite_eq_right nz, WithBot.coe_inj] at z
    rw [spaceValue_trivial h]
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall (fun t => ?_))
    have eq : (fun i => g (HSMul.hSMul t (x i))) = fun _ => g 0 :=
      funext fun _ => congrArg g (sub.elim _ _)
    rw [chartSlope, eq, z, zero_div]
  let : Nontrivial Y := h
  have e := exists_site_cover x
  let s := e.choose
  let y := e.choose_spec.choose
  have val : (fun i => (y i).val) = x := funext e.choose_spec.choose_spec
  have l := chart_through g H (fun i : s.val => i.val) (Q s) (b s) (lim s) T y
  rw [val] at l
  rw [G.value_at _ T s y e.choose_spec.choose_spec]
  exact l

omit [MetricSpace X] in
/-- Every simultaneous right limit scales linearly in the velocities. -/
theorem chartSlope_homogeneous (T : Tensor F A) (U : (I -> Y) -> Real)
    (lim : forall x, Tendsto (chartSlope g a P x T) (nhdsWithin 0 (Set.Ioi 0)) (nhds (U x)))
    (x : I -> Y) {r : Real} (hr : 0 < r) :
    U (fun i => HSMul.hSMul r (x i)) = r * U x := by
  have step : Tendsto (fun h : Real => h*r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    have id0 : Tendsto (fun h : Real => h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr (And.intro ?_ ?_)
    next => simpa only [zero_mul] using id0.mul_const r
    next =>
      have p : Filter.Eventually (fun h : Real => 0 < h) (nhdsWithin 0 (Set.Ioi 0)) :=
        eventually_mem_set.mpr self_mem_nhdsWithin
      exact p.mono fun _ h => mul_pos h hr
  apply tendsto_nhds_unique (lim _)
  refine (((lim x).comp step).const_mul r).congr' (Filter.Eventually.of_forall ?_)
  intro h
  have eq (z : Real) : r * (z / (h*r)) = z / h := by
    rw [<- div_div, mul_comm, <- (div_eq_iff hr.ne').mp (show z/h/r = _ from rfl)]
  simp only [Function.comp_apply, chartSlope, smul_smul, eq]

open MeasureTheory ProjectionOverlap

/-- Reduction of the finite reader identity to a support average on
    homogeneous systems on the whole inner product space. -/
theorem IsSpectralSystem.reader_eq_width_of_flat [DecidableEq X]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E]
    {U : Type*} [MeasurableSpace U] (H : IsSpectralSystem a P)
    (L : Type v) [Fintype L] [Nonempty L] (size : Fintype.card L = 2)
    (m : Measure U) (l : U -> LinearMap (RingHom.id Real) E Real)
    {k : Real} (hk : 0 <= k) (f : E -> X) {V : Set E}
    (hd : Convex Real V) (zero : interior V 0)
    (isom : forall x, V x -> forall y, V y -> dist (f x) (f y) = dist x y)
    (flat : forall (b : Subtype (@IsSiteSet E) -> Real)
      (Q : forall s : Subtype (@IsSiteSet E), RingHom (Classes.{u, max v u, w} s.val F) NNReal),
      IsSpectralSystem b Q ->
      (forall {J : Type u} [Fintype J] {B : J -> Type v} [forall j, Fintype (B j)]
        (T : Tensor F B), Not (T = 0) -> forall (x : J -> E) (r : Real), 0 < r ->
          spaceValue b Q (fun i => HSMul.hSMul r (x i)) T = r * spaceValue b Q x T) ->
      forall t : Finset E, t.Nonempty -> readerCost b Q L t = width m l k t)
    (s : Finset E) (hs : s.Nonempty) (sub : Set.Subset (s : Set E) V)
    (origin : convexHull Real (s : Set E) 0) :
    readerCost a P L (s.image f) = width m l k s := by
  classical
  have e := H.tangent_system f isom zero
  let b := e.choose
  let Q := e.choose_spec.choose
  have G := e.choose_spec.choose_spec.1
  refine H.reader_eq_width_of_tangent L m l size hk f hd zero isom 0 zero ?_ s hs sub origin
  intro t ht
  let : Nonempty t := ht.to_subtype
  have nz : Not (diagonal t F L = 0) := by
    intro h
    let z := Classical.arbitrary L
    have u := congrFun h (fun _ => z)
    have val (j : L) : (fun _ : t => j) = (fun _ => z) <-> j = z :=
      Iff.intro (fun eq => congrFun eq (Classical.arbitrary t)) (fun eq => by rw [eq])
    simp [diagonal, val] at u
  have h := e.choose_spec.choose_spec.2 (diagonal t F L) nz (fun i : t => i.val)
  have final : readerCost b Q L t = spaceValue b Q (fun i : t => i.val) (diagonal t F L) := by
    rw [readerCost, ite_eq_left ht]
  have price := flat b Q G (fun T nz x _ hr =>
    chartSlope_homogeneous f T (fun p => spaceValue b Q p T)
      (e.choose_spec.choose_spec.2 T nz) x hr) t ht
  rw [<- price, final]
  refine h.congr' (Filter.Eventually.of_forall ?_)
  intro r
  unfold chartSlope
  refine congrArg (fun z : Real => z / r) (H.diagonal_eq L _ _ ?_)
  intro p
  simp only [movingSites, zero_add, Finset.mem_image]
  exact Iff.intro
    (fun u => Exists.intro (Subtype.mk u.choose u.choose_spec.1) u.choose_spec.2)
    (fun u => Exists.intro u.choose.val (And.intro u.choose.property u.choose_spec))

end TensorGeometry.Classes

end
