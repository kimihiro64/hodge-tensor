/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.EndpointCoupling
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.FinitePrice
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.RegroupBaseChange

/-!
# Spectral systems on metric spaces

Ordinary points are assigned only to finite subsets containing two
distinct points. The scale of each such set is prescribed separately.
Agreement along inclusions gives one price at every placement, including
repeated indices. A one-point ambient space needs no ordinary point.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w t h

variable {X I J : Type u} {F : Type w} [Field F] {A : I -> Type v}

/-- The finite sets of positive diameter in a metric space. -/
def IsSiteSet (s : Finset X) : Prop := 1 < s.card

/-- Metric characterization of the index domain. -/
theorem isSiteSet_iff [MetricSpace X] (s : Finset X) :
    IsSiteSet s <-> Exists fun i : s => Exists fun j : s => 0 < dist i.val j.val := by
  rw [IsSiteSet, Finset.one_lt_card]
  constructor
  case mp =>
    intro e
    have b := e.choose_spec.2
    exact Exists.intro (Subtype.mk e.choose e.choose_spec.1)
      (Exists.intro (Subtype.mk b.choose b.choose_spec.1) (dist_pos.mpr b.choose_spec.2))
  case mpr =>
    intro e
    exact Exists.intro e.choose.val (And.intro e.choose.property
      (Exists.intro e.choose_spec.choose.val (And.intro e.choose_spec.choose.property
        (dist_pos.mp e.choose_spec.choose_spec))))

/-- The inclusion of two finite configurations. -/
def siteIncl (s t : Subtype (@IsSiteSet X)) (h : s <= t) (i : s.val) : t.val :=
  Subtype.mk i.val (show Membership.mem t.val i.val from
    Finset.mem_of_subset h i.property)

private theorem sites_ne (s : Subtype (@IsSiteSet X)) : Nonempty s.val :=
  (Finset.card_pos.mp (Nat.zero_lt_one.trans s.property)).to_subtype

private theorem upper_sites (s : Subtype (@IsSiteSet X)) (b : Finset X) :
    Exists fun t : Subtype (@IsSiteSet X) => And (s <= t) (b <= t.val) := by
  classical
  have h : s.val <= Union.union s.val b := Finset.subset_union_left
  have p : IsSiteSet (Union.union s.val b) :=
    lt_of_lt_of_le s.property (Finset.card_le_card h)
  exact Exists.intro (Subtype.mk _ p) (And.intro h Finset.subset_union_right)

private theorem sites_directed (X : Type u) : IsDirectedOrder (Subtype (@IsSiteSet X)) := by
  constructor
  intro s t
  exact upper_sites s t.val

private theorem sites_exist (X : Type u) [Nontrivial X] : Nonempty (Subtype (@IsSiteSet X)) := by
  classical
  have e := exists_pair_ne X
  refine Nonempty.intro (Subtype.mk {e.choose, e.choose_spec.choose} ?_)
  rw [IsSiteSet, Finset.card_pair e.choose_spec.choose_spec]
  exact Nat.lt_succ_self _

/-- Scaled spectral points agreeing on all inclusions, with the
    prescribed metric realized by their binary wires. -/
def IsSpectralSystem [MetricSpace X] (a : Subtype (@IsSiteSet X) -> Real)
    (P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal) :
    Prop :=
  And (forall s, 0 < a s) (And (forall s, Monotone (P s))
    (And (CoherentPrices (S := fun s : Subtype (@IsSiteSet X) => (s.val : Type u)) siteIncl a P)
      (forall s (i j : s.val), wireDist (P s) (a s) i j = dist i.val j.val)))

variable {a : Subtype (@IsSiteSet X) -> Real}
    {P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal}

/-- The prescribed scale dominates every distance in its set. -/
theorem IsSpectralSystem.dist_le [MetricSpace X] (H : IsSpectralSystem a P)
    (s : Subtype (@IsSiteSet X)) (i j : s.val) : dist i.val j.val <= a s := by
  rw [<- H.2.2.2 s i j]
  exact (labelPrice_bounds (P s) (H.2.1 s) (H.1 s).le
    (fun z => Or (z = i) (z = j)) i (Or.inl rfl)).2

private theorem wire_baseChange {K : Type u} [Fintype K] {E : Type t} [Field E]
    (c : RingHom F E) (p : RingHom (Classes.{u, max v u, w} K F) NNReal)
    (q : RingHom (Classes.{u, max v u, t} K E) NNReal)
    (hp : Monotone p) (hq : Monotone q) (ext : q.comp (baseChange c) = p)
    (b : Real) (i j : K) : wireDist q b i j = wireDist p b i j := by
  let x := fun k : ULift.{u} Bool => if k.down then j else i
  have eq : Set.range x = fun k => Or (k = i) (k = j) := by
    funext k
    apply propext
    constructor
    case mp =>
      intro e
      rw [<- e.choose_spec]
      unfold x
      split
      next => exact Or.inr rfl
      next => exact Or.inl rfl
    case mpr =>
      intro h
      rcases h with l | r
      case inl => exact Exists.intro (ULift.up false) l.symm
      case inr => exact Exists.intro (ULift.up true) r.symm
  rw [wireDist, wireDist, <- eq]
  exact range_price_baseChange c x hp hq ext b

/-- One extension preserves every old value on every finite subset
    simultaneously, including all scales and all binary wire distances. -/
theorem IsSpectralSystem.extend [MetricSpace X] [Nontrivial X] (H : IsSpectralSystem a P)
    (E : Type t) [Field E] [Algebra F E] :
    Exists fun Q : forall s : Subtype (@IsSiteSet X),
        RingHom (Classes.{u, max v u, t} s.val E) NNReal =>
      And (IsSpectralSystem a Q) (forall s, (Q s).comp (baseChange (algebraMap F E)) = P s) := by
  let : Nonempty (Subtype (@IsSiteSet X)) := sites_exist X
  let : IsDirectedOrder (Subtype (@IsSiteSet X)) := sites_directed X
  let : forall s : Subtype (@IsSiteSet X), Nonempty s.val := sites_ne
  have e := (coherent_scalar_extension_iff (x := @siteIncl X) (P := P)
    (S := fun s : Subtype (@IsSiteSet X) => (s.val : Type u))
    E (fun _ _ _ _ _ => rfl) H.1 H.2.1).mp H.2.2.1
  refine Exists.intro e.choose (And.intro (And.intro H.1 (And.intro
    (fun s => (e.choose_spec.1 s).1) (And.intro e.choose_spec.2 ?_)))
    (fun s => (e.choose_spec.1 s).2))
  intro s i j
  exact (wire_baseChange (algebraMap F E) _ _ (H.2.1 s) (e.choose_spec.1 s).1
    (e.choose_spec.1 s).2 (a s) i j).trans (H.2.2.2 s i j)

/-- A placement factors through a finite site set, even if all the
    indices coincide or there are no indices. -/
theorem exists_site_cover [Nontrivial X] [Finite I] (x : I -> X) :
    Exists fun s : Subtype (@IsSiteSet X) => Exists fun y : I -> s.val =>
      forall i, (y i).val = x i := by
  let r := Set.finite_range x
  have b := upper_sites (sites_exist X).some r.toFinset
  have inside (i : I) : Membership.mem b.choose.val (x i) :=
    Finset.mem_of_subset b.choose_spec.2 (r.mem_toFinset.mpr (Exists.intro i rfl))
  exact Exists.intro b.choose (Exists.intro (fun i => Subtype.mk _ (inside i)) (fun _ => rfl))

variable [Fintype I] [forall i, Fintype (A i)]

open Classical in
/-- Real coordinate at any placement. Use spacePrice for comparison
    with zero tensors. When there are no two distinct sites the only
    possible nonzero price is zero. -/
def spaceValue (a : Subtype (@IsSiteSet X) -> Real)
    (P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal)
    (x : I -> X) (T : Tensor F A) : Real :=
  if e : Exists fun s : Subtype (@IsSiteSet X) => Exists fun y : I -> s.val =>
      forall i, (y i).val = x i then
    bitPrice (P e.choose) (a e.choose) (atSites T e.choose_spec.choose)
  else 0

open Classical in
/-- The zero tensor has bottom price at every placement. -/
def spacePrice (a : Subtype (@IsSiteSet X) -> Real)
    (P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal)
    (x : I -> X) (T : Tensor F A) : WithBot Real :=
  if T = 0 then Bot.bot else (spaceValue a P x T : WithBot Real)

/-- With only one available site, or none at all, the real coordinate vanishes. -/
theorem spaceValue_trivial (h : Not (Nontrivial X)) (x : I -> X) (T : Tensor F A) :
    spaceValue a P x T = 0 := by
  unfold spaceValue
  split
  next e =>
    have w := Finset.one_lt_card.mp e.choose.property
    exact False.elim (h (Nontrivial.mk (Exists.intro w.choose
      (Exists.intro w.choose_spec.2.choose w.choose_spec.2.choose_spec.2))))
  next => rfl

variable [MetricSpace X]

/-- Evaluation in any finite set containing the image gives the same
    number. There is no injectivity assumption on the placement. -/
theorem IsSpectralSystem.value_at (H : IsSpectralSystem a P)
    (x : I -> X) (T : Tensor F A) (s : Subtype (@IsSiteSet X)) (y : I -> s.val)
    (hy : forall i, (y i).val = x i) :
    spaceValue a P x T = bitPrice (P s) (a s) (atSites T y) := by
  have e : Exists fun t : Subtype (@IsSiteSet X) => Exists fun z : I -> t.val =>
      forall i, (z i).val = x i := Exists.intro s (Exists.intro y hy)
  rw [spaceValue, dite_eq_left e]
  have u := upper_sites s e.choose.val
  have l : e.choose <= u.choose := u.choose_spec.2
  have r := u.choose_spec.1
  have eq : (fun i => siteIncl e.choose u.choose l (e.choose_spec.choose i)) =
      (fun i => siteIncl s u.choose r (y i)) :=
    funext (fun i => Subtype.ext ((e.choose_spec.choose_spec i).trans (hy i).symm))
  rw [<- H.2.2.1 e.choose u.choose l, <- H.2.2.1 s u.choose r,
    regroup_atSites, regroup_atSites, eq]

/-- The cover formula respects the bottom price as well. -/
theorem IsSpectralSystem.price_at (H : IsSpectralSystem a P)
    (x : I -> X) (T : Tensor F A) (s : Subtype (@IsSiteSet X)) (y : I -> s.val)
    (hy : forall i, (y i).val = x i) :
    spacePrice a P x T = placedPrice (P s) (a s) y T := by
  rw [spacePrice, placedPrice, H.value_at x T s y hy]

/-- Nonzero tensors with all factors at one point cost zero. -/
theorem IsSpectralSystem.price_single (H : IsSpectralSystem a P)
    (x : X) (T : Tensor F A) (nz : Not (T = 0)) :
    spacePrice a P (fun _ => x) T = (0 : Real) := by
  by_cases h : Nontrivial X
  case neg => rw [spacePrice, ite_eq_right nz, spaceValue_trivial h]
  let : Nontrivial X := h
  have e := exists_site_cover (fun _ : PUnit.{u+1} => x)
  let k := e.choose_spec.choose PUnit.unit
  rw [H.price_at _ T e.choose (fun _ => k) (fun _ => e.choose_spec.choose_spec PUnit.unit)]
  exact placedPrice_single _ (H.2.1 _) (H.1 e.choose).le k T nz

/-- In particular no nonempty site hypothesis is needed for a scalar. -/
theorem IsSpectralSystem.price_scalar [IsEmpty I] (H : IsSpectralSystem a P)
    (x : I -> X) (T : Tensor F A) (nz : Not (T = 0)) :
    spacePrice a P x T = (0 : Real) := by
  by_cases h : Nontrivial X
  case neg => rw [spacePrice, ite_eq_right nz, spaceValue_trivial h]
  let : Nontrivial X := h
  have e := exists_site_cover x
  let : Nonempty e.choose.val := sites_ne e.choose
  rw [H.price_at _ T e.choose _ e.choose_spec.choose_spec]
  exact placedPrice_scalar _ (H.2.1 _) (H.1 e.choose).le _ T nz

/-- Adding any number of trivial factors costs nothing, even if
    the padded placement requires a larger set of sites. -/
theorem IsSpectralSystem.price_pad [Fintype J]
    [forall i : Sum I J, Fintype (Sum.elim A (fun _ => PUnit.{v+1}) i)]
    (H : IsSpectralSystem a P) (x : I -> X) (y : J -> X) (T : Tensor F A) :
    spacePrice a P (Sum.elim x y) (padSlots J T) = spacePrice a P x T := by
  by_cases h : Nontrivial X
  case neg =>
    rw [spacePrice, spacePrice, spaceValue_trivial h, spaceValue_trivial h]
    by_cases eq : T = 0
    case pos => rw [ite_eq_left ((padSlots_zero_iff J T).mpr eq), ite_eq_left eq]
    case neg => rw [ite_eq_right (mt (padSlots_zero_iff J T).mp eq), ite_eq_right eq]
  let : Nontrivial X := h
  have e := exists_site_cover (Sum.elim x y)
  let l := fun i => e.choose_spec.choose (Sum.inl i)
  let r := fun j => e.choose_spec.choose (Sum.inr j)
  have val (i : Sum I J) : (Sum.elim l r i).val = Sum.elim x y i := by
    cases i
    case inl i => exact e.choose_spec.choose_spec (Sum.inl i)
    case inr j => exact e.choose_spec.choose_spec (Sum.inr j)
  rw [H.price_at _ _ e.choose _ val,
    H.price_at x T e.choose l (fun i => e.choose_spec.choose_spec (Sum.inl i))]
  exact placedPrice_pad _ _ _ _ _

/-- Scalar extension agreeing on the finite points preserves the full
    placement price, including its zero convention. -/
theorem IsSpectralSystem.price_baseChange {E : Type t} [Field E] (c : RingHom F E)
    {Q : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, t} s.val E) NNReal}
    (H : IsSpectralSystem a P) (G : IsSpectralSystem a Q)
    (ext : forall s, (Q s).comp (baseChange c) = P s) (x : I -> X) (T : Tensor F A) :
    spacePrice a Q x (A := A) (fun b => c (T b)) = spacePrice a P x T := by
  have eq : (fun b => c (T b)) = (0 : Tensor E A) <-> T = 0 := by
    constructor
    case mp =>
      intro h
      funext b
      exact c.injective ((congrFun h b).trans (map_zero c).symm)
    case mpr =>
      intro h
      rw [h]
      exact funext (fun _ => map_zero c)
  rw [spacePrice, spacePrice]
  by_cases nz : T = 0
  case pos => rw [ite_eq_left (eq.mpr nz), ite_eq_left nz]
  rw [ite_eq_right (mt eq.mp nz), ite_eq_right nz]
  by_cases h : Nontrivial X
  case neg => rw [spaceValue_trivial h, spaceValue_trivial h]
  let : Nontrivial X := h
  have e := exists_site_cover x
  rw [H.value_at x T e.choose _ e.choose_spec.choose_spec,
    G.value_at x _ e.choose _ e.choose_spec.choose_spec, <- ext]
  rfl

/-- Move all indices within one common finite cover. -/
theorem IsSpectralSystem.transport (H : IsSpectralSystem a P) (T : Tensor F A)
    (nz : Not (T = 0)) (x y : I -> X) :
    abs (spaceValue a P x T - spaceValue a P y T) <=
      Finset.univ.sum (fun i => dist (x i) (y i) *
        (Real.log (Fintype.card (A i)) / Real.log 2)) := by
  by_cases h : Nontrivial X
  case neg =>
    have ss := not_nontrivial_iff_subsingleton.mp h
    have zero (i : I) : dist (x i) (y i) = 0 := by rw [ss.elim (x i) (y i), dist_self]
    simp [spaceValue_trivial h, zero]
  let : Nontrivial X := h
  have e := exists_site_cover (Sum.elim x y)
  let : Nonempty e.choose.val := sites_ne _
  let l := fun i => e.choose_spec.choose (Sum.inl i)
  let r := fun i => e.choose_spec.choose (Sum.inr i)
  have hl (i : I) : (l i).val = x i := e.choose_spec.choose_spec (Sum.inl i)
  have hr (i : I) : (r i).val = y i := e.choose_spec.choose_spec (Sum.inr i)
  rw [H.value_at _ T _ _ hl, H.value_at _ T _ _ hr]
  simpa only [H.2.2.2, hl, hr] using
    price_transport (P e.choose) (H.2.1 _) (H.1 e.choose).le T nz l r

/-- Joint convexity on the metric space, with one finite probability
    law coupling all the endpoint choices. -/
theorem IsSpectralSystem.joint {W : Type h} [Fintype W] (H : IsSpectralSystem a P)
    (m : W -> Real) (pos : forall j, 0 <= m j) (one : Finset.univ.sum m = 1)
    (T : Tensor F A) (nz : Not (T = 0)) (x r z : I -> X)
    (coin : I -> W -> Bool) (b : I -> Real)
    (hb : forall i, 0 <= b i) (ht : forall i, b i <= 1)
    (mass : forall i, endpointMean m (fun j => if coin i j then 1 else 0) = b i)
    (dx : forall i, dist (z i) (x i) = (1-b i) * dist (x i) (r i))
    (dr : forall i, dist (z i) (r i) = b i * dist (x i) (r i)) :
    spaceValue a P z T <= endpointMean m (fun j =>
      spaceValue a P (fun i => if coin i j then x i else r i) T) := by
  by_cases h : Nontrivial X
  case neg => simp [spaceValue_trivial h, endpointMean]
  let : Nontrivial X := h
  have e := exists_site_cover (Sum.elim z (Sum.elim x r))
  let : Nonempty e.choose.val := sites_ne _
  let Z := fun i => e.choose_spec.choose (Sum.inl i)
  let L := fun i => e.choose_spec.choose (Sum.inr (Sum.inl i))
  let R := fun i => e.choose_spec.choose (Sum.inr (Sum.inr i))
  have hz (i : I) : (Z i).val = z i := e.choose_spec.choose_spec (Sum.inl i)
  have hl (i : I) : (L i).val = x i := e.choose_spec.choose_spec (Sum.inr (Sum.inl i))
  have hr (i : I) : (R i).val = r i := e.choose_spec.choose_spec (Sum.inr (Sum.inr i))
  have eq (j : W) :
      spaceValue a P (fun i => if coin i j then x i else r i) T =
        bitPrice (P e.choose) (a e.choose)
          (atSites T (fun i => if coin i j then L i else R i)) := by
    apply H.value_at
    intro i
    split
    next => exact hl i
    next => exact hr i
  simp only [H.value_at _ T _ _ hz, eq]
  apply joint_convexity m _ (H.2.1 _) (H.1 e.choose).le pos one T nz L R Z coin b hb ht mass
  next => intro i; rw [H.2.2.2, H.2.2.2, hz, hl, hr]; exact dx i
  next => intro i; rw [H.2.2.2, H.2.2.2, hz, hl, hr]; exact dr i

/-- One common decision for every slot gives the usual two-term
    convexity bound at points dividing the respective segments. -/
theorem IsSpectralSystem.segment (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (x y z : I -> X)
    {b : Real} (hb : 0 <= b) (ht : b <= 1)
    (dx : forall i, dist (z i) (x i) = (1-b) * dist (x i) (y i))
    (dy : forall i, dist (z i) (y i) = b * dist (x i) (y i)) :
    spaceValue a P z T <= b * spaceValue a P x T + (1-b) * spaceValue a P y T := by
  let m := fun j : Bool => if j then b else 1-b
  have pos (j : Bool) : 0 <= m j := by
    cases j
    case false => exact sub_nonneg.mpr ht
    case true => exact hb
  have one : Finset.univ.sum m = 1 := by simp [m]
  have mass (i : I) :
      endpointMean m (fun j => if j then 1 else 0) = (fun _ : I => b) i := by
    simp [endpointMean, m]
  have l := H.joint m pos one T nz x y z (fun _ j => j) (fun _ => b)
    (fun _ => hb) (fun _ => ht) mass dx dy
  simpa only [endpointMean, Fintype.sum_bool, m, Bool.false_eq_true, ite_false, ite_true] using l

/-- Collapse onto any one point and pay the individual transport costs.
    In particular this bounds translations on the entire line. -/
theorem IsSpectralSystem.bound (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (x : I -> X) (p : X) :
    abs (spaceValue a P x T) <= Finset.univ.sum (fun i => dist (x i) p *
      (Real.log (Fintype.card (A i)) / Real.log 2)) := by
  have z := H.price_single p T nz
  rw [spacePrice, ite_eq_right nz, WithBot.coe_inj] at z
  have b := H.transport T nz x (fun _ => p)
  rw [z, sub_zero] at b
  exact b

end TensorGeometry.Classes

end
