/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PlacementFeasibility

/-!
# Prescribing vanishing and positive wire distances

Identify the endpoints of each required zero wire. A positive-scale
point can satisfy the requirements if and only if at least two
classes remain and no required positive wire has been identified.
One point separates all surviving classes with a uniform bound.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w t

variable {S : Type u} {I : Type t} {F : Type w} [Fintype S] [Fintype I] [Field F]

/-- A surjective regrouping pulls a point back with no power correction. -/
theorem exists_surjective_regroup [Nonempty I] (x : I -> S) (hx : Function.Surjective x)
    (f : RingHom (Classes.{u, max v t, w} S F) NNReal) (hf : Monotone f) :
    Exists fun g : RingHom (Classes.{t, v, w} I F) NNReal =>
      And (Monotone g) (forall b, g b = placedValue f x b) := by
  have top : (Set.range x : S -> Prop) = fun _ => True :=
    funext (fun s => propext (iff_true_intro (hx s)))
  have l : 0 < Real.log 2 := Real.log_pos (by exact one_lt_two : (1 : Real) < 2)
  have h := labelPrice_range.{u, v, w, t} f x hf (Real.log 2)
  rw [top, labelPrice_all, div_self l.ne', one_mul] at h
  have eq : 1 = Real.log 2 / Real.log (placedValue.{u, v, w, t} f x 2 : Real) := by
    rw [<- h, div_self l.ne']
  have pos := (labelPrice_range_pos_iff.{u, v, w, t} f x hf l).mp
    (by rw [top, labelPrice_all]; exact l)
  have e := (placed_power_iff f x hf 1 zero_lt_one).mpr (And.intro pos eq)
  exact Exists.intro e.choose (And.intro e.choose_spec.1
    (fun b => (e.choose_spec.2 b).trans (NNReal.rpow_one _)))

/-- The sites occupied by readers of a specified label. -/
def readerImage (x : I -> S) (p : I -> Prop) (s : S) : Prop :=
  Exists fun i => And (p i) (x i = s)

open Classical in
/-- Grouping a shared label leaves one copy at each image reader,
    even when nonreaders join that same fiber. -/
theorem regroup_shared (F : Type w) [Field F] (x : I -> S) (p : I -> Prop)
    {J : Type v} [Fintype J] (z : J) :
    regroup x (ofTensor (shared F p z)) =
      ofTensor (shared F (readerImage x p) (ULift.up.{t} z)) := by
  let put : (s : S) -> ULift.{t} J -> Bundle (fun _ => J) x s :=
    fun _ k i => if p i.val then k.down else z
  let get : (s : S) -> Bundle (fun _ => J) x s -> ULift.{t} J :=
    fun s b => if h : readerImage x p s then
      ULift.up (b (Subtype.mk h.choose h.choose_spec.2)) else ULift.up z
  have eq : placed (shared F p z) x = push put (diagonal S F (ULift.{t} J)) := by
    funext b
    rw [placed, shared, pushDiagonal, pushDiagonal]
    refine Fintype.sum_equiv (Equiv.ulift.{t}).symm _ _ ?_
    intro j
    have e : (fun i => if p i then j else z) = (bundleEquiv (fun _ => J) x).symm b <->
        (fun s => put s ((Equiv.ulift.{t}).symm j)) = b :=
      (bundleEquiv (fun _ => J) x).eq_symm_apply
    simp only [e]
    split <;> rfl
  change ofTensor (placed (shared F p z) x) = _
  rw [eq]
  apply le_antisymm
  case a =>
    refine Exists.intro (send F put) ?_
    change push put (shared F (readerImage x p) (ULift.up.{t} z)) =
      push put (diagonal S F (ULift.{t} J))
    unfold shared
    rw [pushPush]
    congr 1
    funext s j i
    by_cases a : p i.val
    case pos => rw [ite_eq_left (show readerImage x p s from
        Exists.intro i.val (And.intro a i.property))]
    case neg => simp only [put, ite_eq_right a]
  case a =>
    refine Exists.intro (send F get) ?_
    change push get (push put (diagonal S F (ULift.{t} J))) =
      shared F (readerImage x p) (ULift.up.{t} z)
    unfold shared
    rw [pushPush]
    congr 1
    funext s j
    unfold get
    split
    case isTrue h => simp only [put, ite_eq_left h.choose_spec.1]
    case isFalse => rfl

/-- Binary prices pull back along every surjection. All the original
    classes are priced by the same point, including the unoccupied legs. -/
theorem exists_wire_pullback [Nonempty I] (x : I -> S) (hx : Function.Surjective x)
    (f : RingHom (Classes.{u, max v t, w} S F) NNReal) (hf : Monotone f) :
    Exists fun g : RingHom (Classes.{t, v, w} I F) NNReal => And (Monotone g)
      (And (forall b, g b = placedValue f x b)
        (forall a i j, wireDist g a i j = wireDist f a (x i) (x j))) := by
  have e := exists_surjective_regroup.{u, v, w, t} x hx f hf
  refine Exists.intro e.choose (And.intro e.choose_spec.1 (And.intro e.choose_spec.2 ?_))
  intro a i j
  let p := fun b => Or (b = i) (b = j)
  let q := fun s => Or (s = x i) (s = x j)
  have eq : readerImage x p = q := by
    funext s
    apply propext
    constructor
    case mp =>
      intro h
      have a := h.choose_spec.2
      rw [<- a]
      exact h.choose_spec.1.imp (congrArg x) (congrArg x)
    case mpr =>
      intro h
      exact Or.elim h (fun r => Exists.intro i (And.intro (Or.inl rfl) r.symm))
        (fun r => Exists.intro j (And.intro (Or.inr rfl) r.symm))
  change bitPrice e.choose a (ofTensor (shared F p binaryZero.{v})) = labelPrice f a q
  rw [bitPrice, e.choose_spec.2]
  change bitPrice f a (regroup x (ofTensor (shared F p binaryZero.{v}))) = _
  rw [regroup_shared, eq, bitPrice_shared f hf a q (x i) (Or.inl rfl), Fintype.card_ulift,
    Fintype.card_ulift, Fintype.card_fin, Nat.cast_two,
    div_self (Real.log_pos (show (1 : Real) < 2 from one_lt_two)).ne', mul_one]

/-- Pulling back a separating point realizes exactly the fibers of a
    surjection as zero-distance classes at positive scale. The bound
    uses only the number of image sites. -/
theorem exists_wire_partition [Nonempty I] [Nontrivial S] (F : Type w) [Field F]
    (x : I -> S) (hx : Function.Surjective x) :
    Exists fun g : RingHom (Classes.{t, v, w} I F) NNReal => And (Monotone g)
      (forall a : Real, 0 <= a -> forall i j,
        And (x i = x j -> wireDist g a i j = 0)
          (Not (x i = x j) -> a <= (Fintype.card S : Real) * wireDist g a i j)) := by
  have e := exists_separating_point.{u, max v t, w} F S
  have g := exists_wire_pullback.{u, v, w, t} x hx e.choose e.choose_spec.1
  refine Exists.intro g.choose (And.intro g.choose_spec.1 ?_)
  intro a ha i j
  rw [g.choose_spec.2.2]
  constructor
  case left =>
    intro h
    rw [h]
    exact (wirePseudoMetric e.choose e.choose_spec.1 ha).dist_self _
  case right =>
    intro h
    exact e.choose_spec.2 a ha (x i) (x j) (Ne.symm h)

/-- Distances from a fixed site descend through any requested
    identifications. The generating relation need not be symmetric. -/
theorem wire_zero_of_quot_eq (f : RingHom (Classes.{u, v, w} S F) NNReal)
    (hf : Monotone f) {a : Real} (ha : 0 <= a) (R : S -> S -> Prop)
    (h : forall s t, R s t -> wireDist f a s t = 0)
    {i j : S} (eq : Quot.mk R i = Quot.mk R j) : wireDist f a i j = 0 := by
  have respect (s t : S) (e : R s t) : wireDist f a i s = wireDist f a i t := by
    have fwd := wireDist_triangle f hf ha i s t
    have rev := wireDist_triangle f hf ha i t s
    have sym : wireDist f a t s = wireDist f a s t :=
      (wirePseudoMetric f hf ha).dist_comm _ _
    rw [sym, h s t e, add_zero] at rev
    rw [h s t e, add_zero] at fwd
    exact le_antisymm rev fwd
  let d := Quot.lift (wireDist f a i) respect
  exact (congrArg d eq.symm).trans ((wirePseudoMetric f hf ha).dist_self i)

/-- Exact simultaneous feasibility for arbitrary required zero wires R
    and required positive wires P. The quotient enforces the full
    equivalence closure of R, including all paths and reversed edges. -/
theorem exists_wire_pattern_iff [Nonempty S] (F : Type w) [Field F]
    (R P : S -> S -> Prop) {a : Real} (ha : 0 < a) :
    (Exists fun g : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone g) (And (forall i j, R i j -> wireDist g a i j = 0)
        (forall i j, P i j -> 0 < wireDist g a i j))) <->
    And (Nontrivial (Quot R)) (forall i j, P i j -> Not (Quot.mk R i = Quot.mk R j)) := by
  classical
  constructor
  case mp =>
    intro e
    have van := fun {i j : S} => wire_zero_of_quot_eq e.choose e.choose_spec.1 ha.le R
      e.choose_spec.2.1 (i := i) (j := j)
    constructor
    case left =>
      let o := Classical.arbitrary S
      have pos := (all_positive_price_iff.{u, v, w, u} F ha (id : S -> S)).mpr
        Function.surjective_id e.choose e.choose_spec.1
      have d := (labelPrice_pos_iff_wire e.choose e.choose_spec.1 ha.le id o).mp pos
      exact nontrivial_of_ne (Quot.mk R o) (Quot.mk R d.choose)
        (fun eq => d.choose_spec.ne' (van eq))
    case right =>
      intro i j h eq
      exact (e.choose_spec.2.2 i j h).ne' (van eq)
  case mpr =>
    intro h
    let : Nontrivial (Quot R) := h.1
    let : Fintype (Quot R) := Fintype.ofSurjective (Quot.mk R) Quot.mk_surjective
    have e := exists_wire_partition.{u, v, w, u} F (Quot.mk R) Quot.mk_surjective
    refine Exists.intro e.choose (And.intro e.choose_spec.1 (And.intro ?_ ?_))
    case refine_1 =>
      intro i j r
      exact (e.choose_spec.2 a ha.le i j).1 (Quot.sound r)
    case refine_2 =>
      intro i j p
      apply lt_of_not_ge
      intro no
      have gap := (e.choose_spec.2 a ha.le i j).2 (h.2 i j p)
      exact ha.not_ge (gap.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) no))

/-- On a nonempty reader set, positive label price is equivalent to
    positive distance for some pair of readers. -/
theorem labelPrice_pos_iff_pair (f : RingHom (Classes.{u, v, w} S F) NNReal)
    (hf : Monotone f) {a : Real} (ha : 0 <= a) (p : S -> Prop) (hp : Exists p) :
    0 < labelPrice f a p <-> Exists fun i => Exists fun j =>
      And (p i) (And (p j) (0 < wireDist f a i j)) := by
  classical
  constructor
  case mp =>
    intro h
    let o := Subtype.mk hp.choose hp.choose_spec
    let x : Subtype p -> S := Subtype.val
    have eq : (Set.range x : S -> Prop) = p := by
      funext s
      apply propext
      constructor
      case mp =>
        intro e
        rw [<- e.choose_spec]
        exact e.choose.property
      case mpr => exact fun hs => Exists.intro (Subtype.mk s hs) rfl
    rw [<- eq] at h
    have e := (labelPrice_pos_iff_wire f hf ha x o).mp h
    exact Exists.intro o.val (Exists.intro e.choose.val
      (And.intro o.property (And.intro e.choose.property e.choose_spec)))
  case mpr =>
    intro h
    have e := h.choose_spec.choose_spec
    exact e.2.2.trans_le (wireDist_le_labelPrice f hf ha p e.1 e.2.1)

/-- A required zero label identifies every pair reading that label. -/
def coReaders (Z : (S -> Prop) -> Prop) (i j : S) : Prop :=
  Exists fun p => And (Z p) (And (p i) (p j))

/-- Exact feasibility for two arbitrary families of nonempty reader sets.
    Contract all zero labels. A common point works exactly when the
    quotient is nontrivial and every positive label meets two classes. -/
theorem exists_label_pattern_iff [Nonempty S] (F : Type w) [Field F]
    (Z P : (S -> Prop) -> Prop) (hz : forall p, Z p -> Exists p)
    (hp : forall p, P p -> Exists p) {a : Real} (ha : 0 < a) :
    (Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal => And (Monotone f)
      (And (forall p, Z p -> labelPrice f a p = 0) (forall p, P p -> 0 < labelPrice f a p))) <->
    And (Nontrivial (Quot (coReaders Z))) (forall p, P p -> Exists fun i => Exists fun j =>
      And (p i) (And (p j) (Not (Quot.mk (coReaders Z) i = Quot.mk (coReaders Z) j)))) := by
  let R := coReaders Z
  let sep := fun i j => Not (Quot.mk R i = Quot.mk R j)
  constructor
  case mp =>
    intro e
    have hf := e.choose_spec.1
    have van (i j : S) (h : R i j) : wireDist e.choose a i j = 0 := by
      have x := h.choose_spec
      have hi := wireDist_le_labelPrice e.choose hf ha.le h.choose x.2.1 x.2.2
      rw [e.choose_spec.2.1 h.choose x.1] at hi
      exact le_antisymm hi (labelPrice_bounds e.choose hf ha.le
        (fun s => Or (s = i) (s = j)) i (Or.inl rfl)).1
    have parts := (exists_wire_pattern_iff.{u, v, w} F R (fun _ _ => False) ha).mp
      (Exists.intro e.choose (And.intro hf (And.intro van (fun _ _ h => h.elim))))
    refine And.intro parts.1 ?_
    intro p h
    have e' := (labelPrice_pos_iff_pair e.choose hf ha.le p (hp p h)).mp
      (e.choose_spec.2.2 p h)
    have d := e'.choose_spec.choose_spec
    exact Exists.intro e'.choose (Exists.intro e'.choose_spec.choose
      (And.intro d.1 (And.intro d.2.1 (fun eq =>
        d.2.2.ne' (wire_zero_of_quot_eq e.choose hf ha.le R van eq)))))
  case mpr =>
    intro h
    have e := (exists_wire_pattern_iff.{u, v, w} F R sep ha).mpr
      (And.intro h.1 (fun _ _ s => s))
    have hf := e.choose_spec.1
    refine Exists.intro e.choose (And.intro hf (And.intro ?_ ?_))
    case refine_1 =>
      intro p z
      have occ := hz p z
      refine le_antisymm (le_of_not_gt ?_)
        (labelPrice_bounds e.choose hf ha.le p occ.choose occ.choose_spec).1
      intro lt
      have b := (labelPrice_pos_iff_pair e.choose hf ha.le p occ).mp lt
      have d := b.choose_spec.choose_spec
      exact d.2.2.ne' (e.choose_spec.2.1 _ _
        (Exists.intro p (And.intro z (And.intro d.1 d.2.1))))
    case refine_2 =>
      intro p t
      have b := h.2 p t
      have d := b.choose_spec.choose_spec
      apply (labelPrice_pos_iff_pair e.choose hf ha.le p (hp p t)).mpr
      exact Exists.intro b.choose (Exists.intro b.choose_spec.choose
        (And.intro d.1 (And.intro d.2.1 (e.choose_spec.2.2 _ _ d.2.2))))

end TensorGeometry.Classes

end
