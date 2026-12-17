/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Dilation

/-!
# Homogenization of a spectral system on a real normed space

The same limiting point on each finite site set must realize the
limits of all tensor prices. The binary diagonal bounds the scale.
Compactness of the image of the scaled spectrum then suffices even
when there is no countable indexing set for the tensors.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {K : Type u} [Fintype K] [Nonempty K] {F : Type w} [Field F]

private def priceTable (p : Prod Real (Classes.{u, v, w} K F -> NNReal))
    (R : Presentation.{u, v, w} K F) : Real :=
  p.1 / Real.log 2 * Real.log (max 1 (p.2 (ofRep R) : Real))

omit [Nonempty K] in
private theorem table_cont :
    Continuous (priceTable.{u, v, w} (K := K) (F := F)) := by
  apply continuous_pi
  intro R
  have ev : Continuous (fun p : Prod Real (Classes.{u, v, w} K F -> NNReal) =>
      (p.2 (ofRep R) : Real)) :=
    NNReal.continuous_coe.comp ((continuous_apply _).comp continuous_snd)
  exact (continuous_fst.div_const _).mul ((continuous_const.max ev).log
    (fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne'))

private theorem table_point (f : RingHom (Classes.{u, v, w} K F) NNReal)
    (hf : Monotone f) (r : Real) (R : Presentation.{u, v, w} K F) :
    priceTable (r, (f : Classes.{u, v, w} K F -> NNReal)) R = bitPrice f r (ofRep R) := by
  change r / Real.log 2 * Real.log (max 1 (f (ofRep R) : Real)) = _
  unfold bitPrice
  by_cases h : ofRep R = 0
  case pos => simp [h]
  case neg =>
    have l := hf (one_le_of_ne_zero h)
    rw [map_one] at l
    rw [max_eq_right (show 1 <= (f (ofRep R) : Real) by exact_mod_cast l)]

/-- A convergent family of scaled price tables on a fixed finite set
    has a simultaneous spectral realization. The limiting scale may
    vanish. No a priori uniform bound on scales is required. -/
theorem exists_table_limit (Z : Real -> Presentation.{u, v, w} K F -> Real)
    (rep : forall t : Real, 0 < t -> Exists fun r : Real =>
      Exists fun f : RingHom (Classes.{u, v, w} K F) NNReal =>
        And (0 <= r) (And (Monotone f) (forall R, Z t R = bitPrice f r (ofRep R))))
    (conv : forall R, Exists fun y : Real =>
      Filter.Tendsto (fun t => Z t R) Filter.atTop (nhds y)) :
    Exists fun r : Real => Exists fun f : RingHom (Classes.{u, v, w} K F) NNReal =>
      And (0 <= r) (And (Monotone f) (forall R, Filter.Tendsto (fun t => Z t R)
        Filter.atTop (nhds (bitPrice f r (ofRep R))))) := by
  have repr (b : Classes.{u, v, w} K F) :
      Exists fun R : Presentation.{u, v, w} K F => ofRep R = b := by
    refine induction b ?_
    exact fun R => Exists.intro R rfl
  have e := repr 2
  let L := fun R => (conv R).choose
  let B := L e.choose + 1
  have ub := (tendsto_order.mp (conv e.choose).choose_spec).2 B
    (lt_add_of_pos_right _ zero_lt_one)
  have lim : Filter.Tendsto Z Filter.atTop (nhds L) :=
    tendsto_pi_nhds.mpr (fun R => (conv R).choose_spec)
  have cl := ((isCompact_Icc (a := (0 : Real)) (b := B)).prod
    (isCompact_spectralPoints.{u, v, w} (S := K) (R := F))).image table_cont
  have hit := cl.isClosed.mem_of_tendsto lim
  have membership : Membership.mem
      (Set.image priceTable (Set.prod (Set.Icc 0 B) (spectralPoints K F))) L := by
    apply hit
    refine ((Filter.eventually_gt_atTop (0 : Real)).and ub).mono ?_
    intro t ht
    have w := rep t ht.1
    let r := w.choose
    let f := w.choose_spec.choose
    have h := w.choose_spec.choose_spec
    have eq : Z t e.choose = r := by
      rw [h.2.2, e.choose_spec, bitPrice, map_ofNat, NNReal.coe_ofNat]
      have pos := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
      exact ((div_eq_iff pos.ne').mp rfl).symm
    refine Exists.intro (r, (f : Classes.{u, v, w} K F -> NNReal))
      (And.intro (And.intro (And.intro h.1 (eq.ge.trans ht.2.le))
        (Exists.intro f (And.intro h.2.1 rfl))) ?_)
    exact funext (fun R => (table_point f h.2.1 r R).trans (h.2.2 R).symm)
  have p := membership.choose_spec.1.2
  refine Exists.intro membership.choose.1 (Exists.intro p.choose
    (And.intro membership.choose_spec.1.1.1 (And.intro p.choose_spec.1 ?_)))
  intro R
  have eq := congrFun membership.choose_spec.2 R
  have val : bitPrice p.choose membership.choose.1 (ofRep R) = L R := by
    rw [<- table_point p.choose p.choose_spec.1, <- p.choose_spec.2]
    exact eq
  rw [val]
  exact (conv R).choose_spec

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace Real X]
    {a : Subtype (@IsSiteSet X) -> Real}
    {P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal}

omit [Nonempty K] in
private theorem price_div (g : RingHom (Classes.{u, v, w} K F) NNReal)
    (d t : Real) (b : Classes.{u, v, w} K F) :
    bitPrice g (d/t) b = bitPrice g d b / t := by
  rw [bitPrice, bitPrice, div_right_comm d t, div_mul_eq_mul_div]

omit [NormedAddCommGroup X] [NormedSpace Real X] in
private theorem site_nz (s : Subtype (@IsSiteSet X)) : Nonempty s.val :=
  (Finset.card_pos.mp (Nat.zero_lt_one.trans s.property)).to_subtype

/-- Pull back the dilation to the original finite set and divide its
    occupied scale by t. This restores every old wire distance. -/
theorem IsSpectralSystem.dilated_point (H : IsSpectralSystem a P)
    (s : Subtype (@IsSiteSet X)) {t : Real} (ht : 0 < t) :
    Exists fun r : Real => Exists fun g : RingHom (Classes.{u, max v u, w} s.val F) NNReal =>
      And (0 < r) (And (Monotone g)
        (And (forall R : Presentation.{u, max v u, w} s.val F,
          rayPrice a P (fun i : s.val => i.val) R.coeff t = bitPrice g r (ofRep R))
          (forall i j : s.val, wireDist g r i j = dist i.val j.val))) := by
  have pair := (isSiteSet_iff s.val).mp s.property
  have d := pair.choose_spec.choose_spec
  let : Nontrivial X := Nontrivial.mk (Exists.intro _ (Exists.intro _ (dist_pos.mp d)))
  let : Nonempty s.val := site_nz s
  let x := fun i : s.val => HSMul.hSMul t i.val
  have e := exists_site_cover x
  let k := e.choose
  let y := e.choose_spec.choose
  have val (i : s.val) : (y i).val = x i := e.choose_spec.choose_spec i
  have wires (i j : s.val) :
      wireDist (P k) (a k) (y i) (y j) = t * dist i.val j.val := by
    rw [H.2.2.2, val, val, dist_eq_norm, dist_eq_norm i.val]
    unfold x
    rw [<- smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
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
    rw [IsSpectralSystem.value_at.{u, max v u, w} H x R.coeff k y val, price_div]
    exact congrArg (fun z : Real => z / t) (m.choose_spec.2 (ofRep R))
  next =>
    intro i j
    have eq : wireDist m.choose (b/t) i j = wireDist m.choose b i j / t :=
      price_div _ _ _ _
    have old : wireDist (P k) (a k) (y i) (y j) = wireDist m.choose b i j :=
      m.choose_spec.wire (H.2.1 k) i j
    rw [eq, <- old, wires]
    exact (div_eq_iff ht.ne').mpr (mul_comm _ _)

/-- One point on the whole finite subset realizes every ray limit
    there. The scale stays positive because the binary wires persist. -/
theorem IsSpectralSystem.limit_point (H : IsSpectralSystem a P)
    (s : Subtype (@IsSiteSet X)) :
    Exists fun r : Real => Exists fun g : RingHom (Classes.{u, max v u, w} s.val F) NNReal =>
      And (0 < r) (And (Monotone g)
        (And (forall R : Presentation.{u, max v u, w} s.val F,
          Filter.Tendsto (rayPrice a P (fun i : s.val => i.val) R.coeff) Filter.atTop
            (nhds (bitPrice g r (ofRep R))))
          (forall i j : s.val, wireDist g r i j = dist i.val j.val))) := by
  let : Nonempty s.val := site_nz s
  let Z := fun (t : Real) (R : Presentation.{u, max v u, w} s.val F) =>
    rayPrice a P (fun i : s.val => i.val) R.coeff t
  have rep (t : Real) (ht : 0 < t) := H.dilated_point s ht
  have conv (R : Presentation.{u, max v u, w} s.val F) :
      Exists fun y : Real => Filter.Tendsto (fun t => Z t R) Filter.atTop (nhds y) := by
    by_cases h : R.coeff = 0
    case neg =>
      exact Exists.intro _ (IsSpectralSystem.tendsto_ray.{u, max v u, w} H R.coeff h
        (fun i : s.val => i.val))
    have zero := ofRep_zero R (fun i => congrFun h i)
    refine Exists.intro 0 ((tendsto_const_nhds (x := (0 : Real))).congr' ?_)
    refine (Filter.eventually_gt_atTop (0 : Real)).mono ?_
    intro t ht
    have eq := (rep t ht).choose_spec.choose_spec.2.2.1 R
    rw [zero, bitPrice_zero] at eq
    exact eq.symm
  have e := exists_table_limit Z (fun t ht => Exists.intro _ (Exists.intro _
    (And.intro (rep t ht).choose_spec.choose_spec.1.le
      (And.intro (rep t ht).choose_spec.choose_spec.2.1
        (rep t ht).choose_spec.choose_spec.2.2.1)))) conv
  let g := e.choose_spec.choose
  have b := e.choose_spec.choose_spec
  have wire (i j : s.val) : wireDist g e.choose i j = dist i.val j.val := by
    let R : Presentation.{u, max v u, w} s.val F :=
      { alphabet := _, coeff := shared F (fun z => Or (z = i) (z = j)) binaryZero.{max v u} }
    apply tendsto_nhds_unique (b.2.2 R)
    refine tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop (0 : Real)).mono ?_)
    intro t ht
    have h := (rep t ht).choose_spec.choose_spec.2.2
    exact (h.2 i j).symm.trans (h.1 R).symm
  have pair := (isSiteSet_iff s.val).mp s.property
  have pos : 0 < e.choose := by
    have l := (labelPrice_bounds g b.2.1 b.1
      (fun z => Or (z = pair.choose) (z = pair.choose_spec.choose))
      pair.choose (Or.inl rfl)).2
    exact pair.choose_spec.choose_spec.trans_le
      ((wire pair.choose pair.choose_spec.choose).ge.trans l)
  exact Exists.intro _ (Exists.intro g (And.intro pos (And.intro b.2.1
    (And.intro b.2.2 wire))))

variable {I J : Type u} [Fintype I] [Fintype J] {A : I -> Type v}
    [forall i, Fintype (A i)]

omit [NormedSpace Real X] in
open Classical in
/-- Pre-grouping into an intermediate placement leaves every real
    price unchanged, with no injectivity needed at either step. -/
theorem IsSpectralSystem.group_value (H : IsSpectralSystem a P)
    (T : Tensor F A) (y : I -> J) (x : J -> X) :
    spaceValue a P x (placed T y) = spaceValue a P (fun i => x (y i)) T := by
  by_cases h : Nontrivial X
  case neg => rw [spaceValue_trivial h, spaceValue_trivial h]
  let : Nontrivial X := h
  have e := exists_site_cover x
  let z := e.choose_spec.choose
  have hz (j : J) : (z j).val = x j := e.choose_spec.choose_spec j
  rw [IsSpectralSystem.value_at.{u, max v u, w} H x (placed T y) e.choose z hz,
    H.value_at _ _ e.choose (fun i => z (y i)) (fun i => hz (y i))]
  exact congrArg (bitPrice (P e.choose) (a e.choose)) (regroup_atSites T y z)

open Classical in
private theorem ray_group (H : IsSpectralSystem a P)
    (T : Tensor F A) (y : I -> J) (x : J -> X) :
    rayPrice a P x (placed T y) = rayPrice a P (fun i => x (y i)) T := by
  funext t
  rw [rayPrice, rayPrice, H.group_value]

private theorem through (H : IsSpectralSystem a P) (x : J -> X)
    (f : RingHom (Classes.{u, max v u, w} J F) NNReal) (r : Real)
    (lim : forall R : Presentation.{u, max v u, w} J F,
      Filter.Tendsto (rayPrice a P x R.coeff) Filter.atTop (nhds (bitPrice f r (ofRep R))))
    (T : Tensor F A) (y : I -> J) :
    Filter.Tendsto (rayPrice a P (fun i => x (y i)) T) Filter.atTop
      (nhds (bitPrice f r (atSites T y))) := by
  classical
  let R : Presentation.{u, max v u, w} J F := { alphabet := _, coeff := placed T y }
  rw [<- ray_group H T y x]
  exact lim R

/-- A single spectral system on the original space realizes every limit
    simultaneously. The equality holds for every nonzero finite array
    and placement, with no distinctness assumption on the slots. -/
theorem IsSpectralSystem.homogenize (H : IsSpectralSystem a P) :
    Exists fun b : Subtype (@IsSiteSet X) -> Real =>
      Exists fun Q : forall s : Subtype (@IsSiteSet X),
          RingHom (Classes.{u, max v u, w} s.val F) NNReal =>
        And (IsSpectralSystem b Q)
          (forall {J : Type u} [Fintype J] {B : J -> Type v} [forall j, Fintype (B j)]
            (T : Tensor F B), Not (T = 0) -> forall x : J -> X,
              spaceValue b Q x T = rayLimit a P x T) := by
  let b := fun s => (H.limit_point s).choose
  let Q := fun s => (H.limit_point s).choose_spec.choose
  have data (s : Subtype (@IsSiteSet X)) := (H.limit_point s).choose_spec.choose_spec
  have lim (s : Subtype (@IsSiteSet X)) (R : Presentation.{u, max v u, w} s.val F) :
      Filter.Tendsto (rayPrice a P (fun i : s.val => i.val) R.coeff) Filter.atTop
        (nhds (bitPrice (Q s) (b s) (ofRep R))) := (data s).2.2.1 R
  have coh : CoherentPrices (S := fun s : Subtype (@IsSiteSet X) => (s.val : Type u))
      siteIncl b Q := by
    intro s d h z
    refine induction z ?_
    intro R
    have l := through.{u, max v u, w} H (fun i : d.val => i.val) (Q d) (b d)
      (lim d) R.coeff (siteIncl s d h)
    exact tendsto_nhds_unique l (lim s R)
  have G : IsSpectralSystem b Q := And.intro (fun s => (data s).1)
    (And.intro (fun s => (data s).2.1) (And.intro coh (fun s => (data s).2.2.2)))
  refine Exists.intro b (Exists.intro Q (And.intro G ?_))
  intro J hj B hb T nz x
  by_cases h : Nontrivial X
  case neg =>
    rw [spaceValue_trivial h]
    apply tendsto_nhds_unique _ (H.tendsto_ray T nz x)
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall (fun t => ?_))
    rw [rayPrice, spaceValue_trivial h, zero_div]
  let : Nontrivial X := h
  have e := exists_site_cover x
  let s := e.choose
  let y := e.choose_spec.choose
  have val : (fun i => (y i).val) = x := funext e.choose_spec.choose_spec
  have l := through H (fun i : s.val => i.val) (Q s) (b s) (lim s) T y
  rw [val] at l
  rw [G.value_at _ T s y e.choose_spec.choose_spec]
  exact tendsto_nhds_unique l (H.tendsto_ray T nz x)

/-- A linear allowance valid eventually is valid at every positive
    dilation. Its least coefficient is attained. -/
theorem IsSpectralSystem.ray_limit_least (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (x : I -> X) :
    IsLeast {c : Real | Filter.Eventually (fun t : Real =>
      spaceValue a P (fun i => HSMul.hSMul t (x i)) T <= t * c) Filter.atTop}
      (rayLimit a P x T) := by
  constructor
  case left =>
    refine (Filter.eventually_gt_atTop (0 : Real)).mono ?_
    intro t ht
    have h : rayPrice a P x T t <= rayLimit a P x T :=
      (H.ray_lub T nz x).1 (Exists.intro t (And.intro ht rfl))
    have eq : rayPrice a P x T t * t = spaceValue a P (fun i => HSMul.hSMul t (x i)) T :=
      ((div_eq_iff ht.ne').mp rfl).symm
    rw [<- eq, mul_comm t]
    exact mul_le_mul_of_nonneg_right h ht.le
  case right =>
    intro c hc
    apply le_of_tendsto (H.tendsto_ray T nz x)
    refine (Filter.Eventually.and hc (Filter.eventually_gt_atTop (0 : Real))).mono ?_
    intro t ht
    have eq : rayPrice a P x T t * t = spaceValue a P (fun i => HSMul.hSMul t (x i)) T :=
      ((div_eq_iff ht.2.ne').mp rfl).symm
    apply le_of_mul_le_mul_right _ ht.2
    rw [eq, mul_comm c]
    exact ht.1

/-- One system realizes the least homogeneous majorant simultaneously
    for every nonzero array. Even a competing bound on an individual
    array need only dominate the original prices eventually along rays. -/
theorem IsSpectralSystem.least_homogeneous (H : IsSpectralSystem a P) :
    Exists fun b : Subtype (@IsSiteSet X) -> Real =>
      Exists fun Q : forall s : Subtype (@IsSiteSet X),
          RingHom (Classes.{u, max v u, w} s.val F) NNReal =>
        And (IsSpectralSystem b Q)
          (forall {J : Type u} [Fintype J] {B : J -> Type v} [forall j, Fintype (B j)]
            (T : Tensor F B), Not (T = 0) -> forall x : J -> X,
            And (spaceValue a P x T <= spaceValue b Q x T)
              (And (forall s : Real, 0 <= s ->
                spaceValue b Q (fun i => HSMul.hSMul s (x i)) T = s * spaceValue b Q x T)
                (IsLeast {c : Real | Filter.Eventually (fun t : Real =>
                  spaceValue a P (fun i => HSMul.hSMul t (x i)) T <= t * c) Filter.atTop}
                    (spaceValue b Q x T)))) := by
  have e := H.homogenize
  have f := e.choose_spec.choose_spec
  refine Exists.intro _ (Exists.intro _ (And.intro f.1 ?_))
  intro J hj B hb T nz x
  rw [f.2 T nz x]
  refine And.intro (H.ray_bounds T nz x).1
    (And.intro ?_ (H.ray_limit_least T nz x))
  intro s hs
  rw [f.2 T nz, H.ray_homogeneous T nz x hs]

end TensorGeometry.Classes

end
