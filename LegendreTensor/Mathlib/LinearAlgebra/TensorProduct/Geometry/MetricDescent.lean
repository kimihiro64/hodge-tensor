/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Regrouping

/-!
# Descent through the metric quotient

Every finite spectral point of positive scale descends to one point
on its metric quotient. All class values and placed prices are recovered
from that point. The construction is independent of representatives.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {S Q I : Type u} {F : Type w} [Fintype S] [Fintype Q] [Fintype I] [Field F]
    (f : RingHom (Classes.{u, max u v, w} S F) NNReal)

/-- Moving sites through zero distance preserves actual evaluations at positive scale. -/
theorem regroup_eval_eq [Nonempty S] (hf : Monotone f) {a : Real} (ha : 0 < a)
    (p : S -> S) (hz : forall i, wireDist f a i (p i) = 0)
    (b : Classes.{u, max u v, w} S F) : f b = f (regroup p b) := by
  by_cases z : b = 0
  case pos =>
    rw [z, map_zero]
    exact (map_zero (placedValue.{u, max u v, w, u} f p)).symm
  case neg =>
    have eq : bitPrice f a b = bitPrice f a (regroup p b) := by
      revert z
      refine induction b ?_
      intro P hn
      have ne : Not (P.coeff = 0) := by
        intro h
        exact hn (ofRep_zero P (fun b => congrFun h b))
      have e := bitPrice_eq_of_zero_dist f hf ha.le P.coeff ne id p hz
      change bitPrice f a (regroup id (ofRep P)) = _ at e
      rw [regroup_id] at e
      exact e
    have lo := hf (one_le_of_ne_zero z)
    have hi := hf (regroup_mono p (one_le_of_ne_zero z))
    rw [map_one] at lo
    change placedValue f p 1 <= placedValue f p b at hi
    rw [map_one] at hi
    have d := div_pos ha (Real.log_pos (show (1 : Real) < 2 from one_lt_two))
    have left := NNReal.coe_pos.mpr (zero_lt_one.trans_le lo)
    have right := NNReal.coe_pos.mpr (zero_lt_one.trans_le hi)
    unfold bitPrice at eq
    exact NNReal.eq (Real.log_injOn_pos left right
      ((mul_eq_mul_left_iff.mp eq).resolve_right d.ne'))

/-- A point on Q prices each original class exactly by grouping along q. -/
def Descends (q : S -> Q) (g : RingHom (Classes.{u, max u v, w} Q F) NNReal) : Prop :=
  And (Monotone g) (forall b, f b = g (regroup q b))

variable {f} {q : S -> Q} {g : RingHom (Classes.{u, max u v, w} Q F) NNReal}

/-- Evaluation on any choice of representatives recovers the quotient point. -/
theorem Descends.section_eval (h : Descends f q g)
    (r : Q -> S) (hr : Function.RightInverse r q) (b : Classes.{u, max u v, w} Q F) :
    g b = f (regroup r b) := by
  have eq : (fun i => q (r i)) = id := funext hr
  rw [h.2, regroup_comp, eq, regroup_id]

/-- No dependence on a section remains even on arbitrary tensor classes. -/
theorem Descends.unique (h : Descends f q g)
    {l : RingHom (Classes.{u, max u v, w} Q F) NNReal}
    (k : Descends f q l) (sur : Function.Surjective q) : g = l := by
  have e := sur.hasRightInverse
  exact RingHom.ext (fun b =>
    (h.section_eval e.choose e.choose_spec b).trans (k.section_eval e.choose e.choose_spec b).symm)

/-- Factorization preserves all wire distances, at every scale. -/
theorem Descends.wire [Nonempty S] (h : Descends f q g) (sur : Function.Surjective q)
    (a : Real) (i j : S) : wireDist f a i j = wireDist g a (q i) (q j) := by
  have e := exists_wire_pullback.{u, max v u, w, u} q sur g h.1
  have eq : f = e.choose :=
    RingHom.ext (fun b => (h.2 b).trans (e.choose_spec.2.1 b).symm)
  rw [eq]
  exact e.choose_spec.2.2 a i j

/-- The same quotient evaluation realizes all tensor prices with the
    exact bottom convention. -/
theorem Descends.price (h : Descends f q g) (a : Real) {A : I -> Type v}
    [forall i, Fintype (A i)] (T : Tensor F A) (x : I -> S) :
    placedPrice f a x T = placedPrice g a (fun i => q (x i)) T := by
  simp only [placedPrice, bitPrice, h.2, regroup_atSites]

/-- Moving every site to its representative keeps the scale of the
    full label. This does not require a prior point on the quotient. -/
private theorem section_log [Nonempty S] (hf : Monotone f) {a : Real} (ha : 0 < a)
    (r : Q -> S) (hr : Function.RightInverse r q)
    (hz : forall i j, q i = q j -> wireDist f a i j = 0) :
    Real.log (placedValue.{u, max v u, w, u} f r 2 : Real) = Real.log 2 := by
  let p := fun i => r (q i)
  have mv (i : S) : wireDist f a i (p i) = 0 := hz i _ (hr (q i)).symm
  have e := regroup_eval_eq f hf ha p mv 2
  rw [map_ofNat] at e
  have eq : Set.range p = Set.range r := by
    ext i
    constructor
    case mp =>
      intro h
      exact Exists.intro (q h.choose) h.choose_spec
    case mpr =>
      intro h
      exact Exists.intro (r h.choose)
        (show r (q (r h.choose)) = i by rw [hr, h.choose_spec])
  let i := Classical.arbitrary S
  let : Nonempty Q := Nonempty.intro (q i)
  have h := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
  have lhs := labelPrice_range.{u, max v u, w, u} f p hf (Real.log 2)
  have rhs := labelPrice_range.{u, max v u, w, u} f r hf (Real.log 2)
  change (2 : NNReal) = placedValue.{u, max v u, w, u} f p 2 at e
  rw [eq, div_self h.ne', one_mul, <- e, NNReal.coe_ofNat] at lhs
  rw [div_self h.ne', one_mul] at rhs
  exact rhs.symm.trans lhs

/-- Precisely the surjections that identify only zero-distance pairs
    allow the original point to factor. -/
theorem exists_descends_iff [Nonempty S] (hf : Monotone f) {a : Real} (ha : 0 < a)
    (q : S -> Q) (sur : Function.Surjective q) :
    (Exists fun l => Descends f q l) <->
      forall i j, q i = q j -> wireDist f a i j = 0 := by
  constructor
  case mp =>
    intro e i j eq
    rw [e.choose_spec.wire sur, eq]
    exact (wirePseudoMetric e.choose e.choose_spec.1 ha.le).dist_self _
  case mpr =>
    intro hz
    let r := Function.surjInv sur
    have hr : Function.RightInverse r q := Function.surjInv_eq sur
    let : Nonempty Q := Nonempty.intro (q (Classical.arbitrary S))
    have eq := section_log hf ha r hr hz
    have two := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
    have pos : 1 < placedValue.{u, max v u, w, u} f r 2 := by
      refine (one_le_placed_two f r hf).lt_of_ne ?_
      intro z
      rw [<- z, NNReal.coe_one, Real.log_one] at eq
      exact two.ne eq
    have h := (placed_power_iff f r hf 1 zero_lt_one).mpr
      (And.intro pos (by rw [eq, div_self two.ne']))
    refine Exists.intro h.choose (And.intro h.choose_spec.1 ?_)
    intro b
    rw [h.choose_spec.2, NNReal.rpow_one]
    change f b = f (regroup r (regroup q b))
    rw [regroup_comp]
    exact regroup_eval_eq f hf ha _ (fun i => hz i _ (hr (q i)).symm) b

/-- At positive ambient scale, requiring descent through arbitrary
    identifications is equivalent to vanishing on the generating wires. -/
theorem descends_quot_iff [Nonempty S] (hf : Monotone f) {a : Real} (ha : 0 < a)
    (R : S -> S -> Prop) [Fintype (Quot R)] :
    (Exists fun l => Descends f (Quot.mk R) l) <->
      forall i j, R i j -> wireDist f a i j = 0 := by
  rw [exists_descends_iff hf ha _ Quot.mk_surjective]
  constructor
  case mp => exact fun e i j r => e i j (Quot.sound r)
  case mpr => exact fun h _ _ eq => wire_zero_of_quot_eq f hf ha.le R h eq

/-- A point with no further identifications defines a genuine metric.
    The structure is explicit to keep different spectral points separate. -/
@[instance_reducible]
def wireMetric (g : RingHom (Classes.{u, v, w} Q F) NNReal) (hg : Monotone g)
    {a : Real} (ha : 0 <= a) (sep : forall i j, wireDist g a i j = 0 -> i = j) :
    MetricSpace Q where
  toPseudoMetricSpace := wirePseudoMetric g hg ha
  eq_of_dist_eq_zero := fun {i j} h => sep i j h

/-- Merging exactly the zero pairs produces the unique descended point
    with no remaining zero pairs of distinct sites. -/
theorem exists_separated_descendant [Nonempty S] (hf : Monotone f) {a : Real} (ha : 0 < a)
    (q : S -> Q) (sur : Function.Surjective q)
    (ker : forall i j, q i = q j <-> wireDist f a i j = 0) :
    Exists fun l => And (Descends f q l)
      (And (forall h, Descends f q h -> l = h)
        (forall i j, wireDist l a i j = 0 -> i = j)) := by
  have e := (exists_descends_iff hf ha q sur).mpr (fun i j => (ker i j).mp)
  have h := e.choose_spec
  refine Exists.intro e.choose (And.intro h (And.intro (fun _ p => h.unique p sur) ?_))
  intro i j z
  have l := sur i
  have r := sur j
  rw [<- l.choose_spec, <- r.choose_spec] at z
  rw [<- l.choose_spec, <- r.choose_spec, ker, h.wire sur]
  exact z

open Classical in
/-- The finite quotient by wire distance zero, with its actual
    spectral point and metric. Descent preserves every class and
    hence every placed price, with no dependence on representatives. -/
theorem exists_metric_quotient [Nonempty S] (hf : Monotone f) {a : Real} (ha : 0 < a) :
    let R := fun i j => wireDist f a i j = 0
    letI : Fintype (Quot R) := Fintype.ofSurjective (Quot.mk R) Quot.mk_surjective
    Exists fun l => And (Descends f (Quot.mk R) l)
      (And (forall h, Descends f (Quot.mk R) h -> l = h)
        (Exists fun d : MetricSpace (Quot R) =>
          And (forall i j, d.dist i j = wireDist l a i j)
            (forall i j, d.dist (Quot.mk R i) (Quot.mk R j) = wireDist f a i j))) := by
  intro R
  let : Fintype (Quot R) := Fintype.ofSurjective (Quot.mk R) Quot.mk_surjective
  have ker (i j : S) : Quot.mk R i = Quot.mk R j <-> wireDist f a i j = 0 :=
    Iff.intro (wire_zero_of_quot_eq f hf ha.le R (fun _ _ h => h)) (fun h =>
      Quot.sound (r := R) h)
  have e := exists_separated_descendant hf ha (Quot.mk R) Quot.mk_surjective ker
  have h := e.choose_spec.1
  let d := wireMetric e.choose h.1 ha.le e.choose_spec.2.2
  exact Exists.intro e.choose (And.intro h (And.intro e.choose_spec.2.1
    (Exists.intro d (And.intro (fun _ _ => rfl)
      (fun i j => (h.wire Quot.mk_surjective a i j).symm)))))

/-- Descent is equivalent to the preservation of every evaluation after
    replacing each site by a fixed representative of its fiber. -/
theorem exists_descends_iff_representatives [Nonempty S]
    (hf : Monotone f) (r : Q -> S) (hr : Function.RightInverse r q) :
    (Exists fun l => Descends f q l) <->
      forall b : Classes.{u, max u v, w} S F, f b = f (regroup (fun i => r (q i)) b) := by
  constructor
  case mp =>
    intro e b
    have h := e.choose_spec.section_eval r hr (regroup q b)
    rw [regroup_comp] at h
    exact (e.choose_spec.2 b).trans h
  case mpr =>
    intro h
    refine (exists_descends_iff hf zero_lt_one q hr.surjective).mpr ?_
    intro i j eq
    let p := fun b => Or (b = i) (b = j)
    have miss : readerImage (fun s => r (q s)) p = fun b => b = r (q j) := by
      funext b
      apply propext
      constructor
      case mp =>
        intro t
        have k := t.choose_spec
        rw [<- k.2]
        rcases k.1 with l | u
        case inl => rw [l]; exact congrArg r eq
        case inr => rw [u]
      case mpr => exact fun e => Exists.intro j (And.intro (Or.inr rfl) e.symm)
    change bitPrice f 1 (ofTensor (shared F p binaryZero.{max u v})) = 0
    have e := h (ofTensor (shared F p binaryZero.{max u v}))
    rw [regroup_shared, miss, shared_single, map_one] at e
    rw [bitPrice, e, NNReal.coe_one, Real.log_one, mul_zero]

end TensorGeometry.Classes

end
