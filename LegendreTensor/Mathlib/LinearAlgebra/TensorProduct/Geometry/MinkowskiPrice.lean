/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Dilation
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelHull
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# The optimal uniform charge for a displacement

For an ordinary spectral system on a normed space, the limiting
price of a displacement is the least possible upper bound on the
price increment, simultaneously at all base placements. For a shared
label this gives the optimal cost of adding a finite set by Minkowski
addition. No homogeneity is assumed for either characterization.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open scoped Pointwise

universe u v w

variable {X I : Type u} [NormedAddCommGroup X] [NormedSpace Real X]
    {F : Type w} [Field F] {A : I -> Type v} [Fintype I] [forall i, Fintype (A i)]
    {a : Subtype (@IsSiteSet X) -> Real}
    {P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal}

/-- The slope at infinity bounds the price of moving from any
    placement by the given displacement. The fixed transport cost
    of removing the base placement disappears after normalization. -/
theorem IsSpectralSystem.increment_le_ray (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (x y : I -> X) :
    spaceValue a P (fun i => x i + y i) T - spaceValue a P x T <= rayLimit a P y T := by
  let c := rayBound A x - spaceValue a P x T
  have vanish : Filter.Tendsto (fun t : Real => c/t) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have lim := (H.tendsto_ray T nz y).add vanish
  rw [add_zero] at lim
  apply ge_of_tendsto lim
  refine (Filter.eventually_ge_atTop (1 : Real)).mono ?_
  intro t ht
  have pos := zero_lt_one.trans_le ht
  have sec := H.secant T nz x y zero_le_one ht pos
  simp only [one_smul, one_mul] at sec
  have tr := H.transport T nz (fun i => x i + HSMul.hSMul t (y i))
    (fun i => HSMul.hSMul t (y i))
  simp only [dist_add_self_left] at tr
  have bound := (le_abs_self _).trans tr
  rw [rayPrice, <- add_div]
  apply le_of_mul_le_mul_right _ pos
  have cancel (v : Real) : v/t*t = v := ((div_eq_iff pos.ne').mp rfl).symm
  rw [cancel, mul_comm _ t]
  unfold c rayBound
  linarith only [sec, bound]

/-- A base-independent price allowance is valid exactly when it
    covers the limiting price. Necessity uses the same displacement
    repeatedly, starting from the collapsed placement. -/
theorem IsSpectralSystem.increment_iff (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (y : I -> X) (M : Real) :
    (forall x : I -> X, spaceValue a P (fun i => x i + y i) T - spaceValue a P x T <= M) <->
      rayLimit a P y T <= M := by
  refine Iff.intro (fun cap => ?_) (fun h x => (H.increment_le_ray T nz x y).trans h)
  have step (n : Nat) :
      spaceValue a P (fun i => HSMul.hSMul (n : Real) (y i)) T <= (n : Real) * M := by
    induction n with
    | zero =>
      have z := H.price_single 0 T nz
      rw [spacePrice, ite_eq_right nz, WithBot.coe_inj] at z
      simp only [Nat.cast_zero, zero_smul, z, zero_mul, le_refl]
    | succ n ih =>
      have h := cap (fun i => HSMul.hSMul (n : Real) (y i))
      simp only [Nat.cast_succ, add_smul, one_smul, add_mul, one_mul]
      linarith only [h, ih]
  apply (H.ray_lub T nz y).2
  intro z hz
  have e := exists_nat_gt hz.choose
  have pos := hz.choose_spec.1.trans e.choose_spec
  rw [hz.choose_spec.2]
  refine le_trans (H.ray_mono T nz y hz.choose_spec.1 e.choose_spec.le) ?_
  apply le_of_mul_le_mul_right _ pos
  have cancel (v : Real) : v/(e.choose : Real)*e.choose = v := ((div_eq_iff pos.ne').mp rfl).symm
  rw [rayPrice, cancel, mul_comm M]
  exact step e.choose

/-- An equivalent test using all positive scales, with no limit
    left in the hypotheses. -/
theorem IsSpectralSystem.increment_iff_dilates (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (y : I -> X) (M : Real) :
    (forall x : I -> X, spaceValue a P (fun i => x i + y i) T - spaceValue a P x T <= M) <->
      forall t : Real, 0 < t ->
        spaceValue a P (fun i => HSMul.hSMul t (y i)) T <= t * M := by
  rw [H.increment_iff T nz]
  have l := H.ray_lub T nz y
  have cancel (z t : Real) (ht : 0 < t) : z/t*t = z := ((div_eq_iff ht.ne').mp rfl).symm
  constructor
  case mp =>
    intro h t ht
    have r : rayPrice a P y T t <= M := (l.1 (Exists.intro t (And.intro ht rfl))).trans h
    have e := mul_le_mul_of_nonneg_right r ht.le
    rwa [rayPrice, cancel _ _ ht, mul_comm M] at e
  case mpr =>
    intro h
    apply l.2
    intro z hz
    rw [hz.choose_spec.2]
    apply le_of_mul_le_mul_right _ hz.choose_spec.1
    rw [rayPrice, cancel _ _ hz.choose_spec.1, mul_comm M]
    exact h _ hz.choose_spec.1

variable (L : Type v) [Fintype L] [Nonempty L] [DecidableEq X]

private theorem label_nz (F : Type w) [Field F] (J : Type u) [Nonempty J] :
    Not (diagonal J F L = 0) := by
  classical
  intro h
  let z := Classical.arbitrary L
  have e := congrFun h (fun _ => z)
  have val (j : L) : (fun _ : J => j) = (fun _ => z) <-> j = z :=
    Iff.intro (fun eq => congrFun eq (Classical.arbitrary J)) (fun eq => by rw [eq])
  simp [diagonal, val] at e

omit [NormedSpace Real X] in
/-- Computing the cost of readers parametrized by any finite
    nonempty list, with possible coincidences. -/
theorem IsSpectralSystem.reader_image (H : IsSpectralSystem a P) [Nonempty I] (x : I -> X) :
    spaceValue a P x (diagonal I F L) = readerCost a P L (Finset.univ.image x) := by
  apply H.diagonal_eq L
  intro p
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

omit [NormedSpace Real X] in
private theorem reader_map (H : IsSpectralSystem a P) {s : Finset X}
    (hs : s.Nonempty) (x : X -> X) :
    spaceValue a P (fun i : s => x i.val) (diagonal s F L) = readerCost a P L (s.image x) := by
  let : Nonempty s := hs.to_subtype
  apply H.diagonal_eq L
  intro p
  rw [Finset.mem_image]
  exact Iff.intro
    (fun e => Exists.intro (Subtype.mk e.choose e.choose_spec.1) e.choose_spec.2)
    (fun e => Exists.intro e.choose.val (And.intro e.choose.property e.choose_spec))

/-- A common translation of the whole finite set leaves its price
    unchanged. -/
theorem IsSpectralSystem.reader_translate (H : IsSpectralSystem a P) {s : Finset X}
    (hs : s.Nonempty) (v : X) :
    readerCost a P L (s.image (fun x => x+v)) = readerCost a P L s := by
  let : Nonempty s := hs.to_subtype
  rw [<- reader_map L H hs, H.translate _ (label_nz L F s), readerCost, ite_eq_left hs]

/-- Sharp Minkowski increment test. A single allowance covers all
    nonempty base sets if and only if it bounds every normalized
    dilation of the set being added. Only the latter set is dilated. -/
theorem IsSpectralSystem.reader_sum_iff (H : IsSpectralSystem a P)
    {t : Finset X} (ht : t.Nonempty) (M : Real) :
    (forall s : Finset X, s.Nonempty ->
      readerCost a P L (s+t) - readerCost a P L s <= M) <->
    forall r : Real, 0 < r ->
      readerCost a P L (t.image (fun y => HSMul.hSMul r y)) <= r * M := by
  let : Nonempty t := ht.to_subtype
  constructor
  case mp =>
    intro h
    have step := H.increment_iff_dilates _ (label_nz L F t) (fun i : t => i.val) M
    have all := step.mp (by
      intro x
      let z := fun i : t => x i + i.val
      rw [H.reader_image L z, H.reader_image L x]
      have sub : Finset.univ.image z <= Finset.univ.image x + t := by
        intro p hp
        have e := Finset.mem_image.mp hp
        rw [<- e.choose_spec.2]
        exact Finset.add_mem_add (Finset.mem_image_of_mem x e.choose_spec.1) e.choose.property
      have up := H.reader_mono L (Finset.univ_nonempty.image z) sub
      exact (sub_le_sub up le_rfl).trans (h _ (Finset.univ_nonempty.image x)))
    intro r hr
    rw [<- reader_map L H ht]
    exact all r hr
  case mpr =>
    intro h s hs
    let : Nonempty s := hs.to_subtype
    let x := fun i : Prod s t => i.1.val
    let y := fun i : Prod s t => i.2.val
    let i : s := Subtype.mk _ hs.choose_spec
    let j : t := Subtype.mk _ ht.choose_spec
    have step := H.increment_iff_dilates _ (label_nz L F (Prod s t)) y M
    have inc := step.mpr (by
      intro r hr
      refine le_trans (le_of_eq (H.diagonal_eq L _ (t.image (fun z => HSMul.hSMul r z)) ?_))
        (h r hr)
      intro p
      rw [Finset.mem_image]
      exact Iff.intro
        (fun e => Exists.intro (i, Subtype.mk _ e.choose_spec.1) e.choose_spec.2)
        (fun e => Exists.intro _ (And.intro e.choose.2.property e.choose_spec))) x
    have left : spaceValue a P x (diagonal (Prod s t) F L) = readerCost a P L s := by
      apply H.diagonal_eq L
      intro p
      exact Iff.intro (fun hp => Exists.intro (Subtype.mk p hp, j) rfl)
        (fun e => e.choose_spec.subst e.choose.1.property)
    have sum : spaceValue a P (fun k => x k + y k) (diagonal (Prod s t) F L) =
        readerCost a P L (s+t) := by
      apply H.diagonal_eq L
      intro p
      rw [Finset.mem_add]
      constructor
      case mp =>
        intro e
        have q := e.choose_spec.2
        exact Exists.intro (Subtype.mk _ e.choose_spec.1, Subtype.mk _ q.choose_spec.1)
          q.choose_spec.2
      case mpr =>
        intro e
        exact Exists.intro _ (And.intro e.choose.1.property
          (Exists.intro _ (And.intro e.choose.2.property e.choose_spec)))
    rwa [sum, left] at inc

/-- Uniform subadditivity on finite Minkowski sums is equivalent
    to exact positive homogeneity of the label price, even without
    assuming that the prices of other tensors scale linearly. -/
theorem IsSpectralSystem.reader_subadditive_iff (H : IsSpectralSystem a P) :
    (forall s t : Finset X, s.Nonempty -> t.Nonempty ->
      readerCost a P L (s+t) <= readerCost a P L s + readerCost a P L t) <->
    forall t : Finset X, t.Nonempty -> forall r : Real, 0 < r ->
      readerCost a P L (t.image (fun y => HSMul.hSMul r y)) = r * readerCost a P L t := by
  constructor
  case mp =>
    intro h
    have upper (t : Finset X) (ht : t.Nonempty) :=
      (H.reader_sum_iff L ht (readerCost a P L t)).mp (fun s hs => by
        rw [sub_le_iff_le_add, add_comm (readerCost a P L t)]
        exact h s t hs ht)
    intro t ht r hr
    apply le_antisymm (upper t ht r hr)
    let v := fun y : X => HSMul.hSMul r y
    have lower := upper (t.image v) (ht.image v) (1/r) (div_pos zero_lt_one hr)
    have inv : (1 : Real)/r*r = 1 := ((div_eq_iff hr.ne').mp rfl).symm
    simp only [Finset.image_image, Function.comp_def, v, smul_smul, inv,
      one_smul, Finset.image_id'] at lower
    have e := mul_le_mul_of_nonneg_right lower hr.le
    rw [mul_comm (1/r), mul_assoc, inv, mul_one, mul_comm _ r] at e
    exact e
  case mpr =>
    intro h s t hs ht
    have step := (H.reader_sum_iff L ht (readerCost a P L t)).mpr (fun r hr => (h t ht r hr).le)
    rw [add_comm (readerCost a P L s), <- sub_le_iff_le_add]
    exact step s hs

/-- The whole-system homogeneity premise used in the chart theorem
    gives the upper bound for every pair of finite reader sets. -/
theorem IsSpectralSystem.reader_sum_le (H : IsSpectralSystem a P)
    (scale : forall {J : Type u} [Fintype J] {B : J -> Type v} [forall j, Fintype (B j)]
      (T : Tensor F B), Not (T = 0) -> forall (x : J -> X) (r : Real), 0 < r ->
        spaceValue a P (fun i => HSMul.hSMul r (x i)) T = r * spaceValue a P x T)
    {s t : Finset X} (hs : s.Nonempty) (ht : t.Nonempty) :
    readerCost a P L (s+t) <= readerCost a P L s + readerCost a P L t := by
  refine (H.reader_subadditive_iff L).mpr ?_ s t hs ht
  intro u hu r hr
  let : Nonempty u := hu.to_subtype
  rw [<- reader_map L H hu, readerCost, ite_eq_left hu]
  exact scale _ (label_nz L F u) (fun i : u => i.val) r hr

end TensorGeometry.Classes

end
