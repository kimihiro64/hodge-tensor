/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireFeasibility

/-!
# Coherence of placements

A two-stage grouping flattens to direct grouping by a bijection in each
output fiber. The comparison works with empty fibers and repeated sites.
At positive occupied scale the same local point works for every further
placement. At zero scale the nonzero prices vanish, and zero retains
its bottom price in both cases.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w t s

variable {I : Type t} {S : Type s} {K : Type u} {A : I -> Type v} {F : Type w}

/-- Flatten nested tuples separately over each final site. -/
def flattenBundle (A : I -> Type v) (x : I -> S) (y : S -> K) (k : K) :
    Equiv (Bundle (Bundle A x) y k) (Bundle A (fun i => y (x i)) k) where
  toFun b i := b (Subtype.mk (x i.val) i.property) (Subtype.mk i.val rfl)
  invFun b j i := b (Subtype.mk i.val ((congrArg y i.property).trans j.property))
  left_inv b := by
    funext j i
    cases j with
    | mk a h =>
      cases i with
      | mk i hi =>
        change x i = a at hi
        subst a
        rfl
  right_inv _ := rfl

/-- Flattening preserves every coefficient over any scalar type. -/
theorem placed_comp (T : Tensor F A) (x : I -> S) (y : S -> K)
    (b : (k : K) -> Bundle (Bundle A x) y k) :
    placed (placed T x) y b =
      placed T (fun i => y (x i)) (fun k => flattenBundle A x y k (b k)) := rfl

/-- Grouping changes the addresses of entries by a bijection. -/
theorem placed_zero_iff [Zero F] (T : Tensor F A) (x : I -> S) :
    placed T x = 0 <-> T = 0 := by
  constructor
  case mp =>
    intro h
    funext b
    have e := congrFun h (bundleEquiv A x b)
    simpa only [placed, Equiv.symm_apply_apply, Pi.zero_apply] using e
  case mpr =>
    intro h
    rw [h]
    rfl

namespace Classes

variable [Fintype I] [Fintype S] [Fintype K] [Field F] [forall i, Fintype (A i)]

open Classical in
/-- With distinct index universes the final direct alphabet may need
    lifting to the universe of the intermediate site type. -/
theorem regroup_atSites_lift (T : Tensor F A) (x : I -> S) (y : S -> K) :
    regroup y (atSites T x) =
      ofTensor (X := fun k => ULift.{s} (Bundle A (fun i => y (x i)) k))
        (R := F) (fun b => placed T (fun i => y (x i)) (fun k => (b k).down)) := by
  let P : Presentation.{u, max v t s, w} K F :=
    { alphabet := _, coeff := placed (placed T x) y }
  let Q : Presentation.{u, max v t s, w} K F :=
    { alphabet := fun k => ULift.{s} (Bundle A (fun i => y (x i)) k)
      coeff := fun b => placed T (fun i => y (x i)) (fun k => (b k).down) }
  exact ofEquiv (A := P) (B := Q)
    (fun k => (flattenBundle A x y k).trans Equiv.ulift.symm) (fun _ => rfl)

open Classical in
/-- Direct and nested placements give the same class. -/
theorem regroup_atSites {J : Type t} [Fintype J] (T : Tensor F A) (x : I -> J) (y : J -> K) :
    regroup y (atSites T x) = atSites T (fun i => y (x i)) := by
  let P : Presentation.{u, max v t, w} K F := { alphabet := _, coeff := placed (placed T x) y }
  let Q : Presentation.{u, max v t, w} K F :=
    { alphabet := _, coeff := placed T (fun i => y (x i)) }
  exact ofEquiv (A := P) (B := Q) (flattenBundle A x y) (placed_comp T x y)

/-- Grouping along the composite is functorial on all tensor classes. -/
theorem regroup_comp {J : Type t} [Fintype J] (x : I -> J) (y : J -> K)
    (b : Classes.{t, v, w} I F) :
    regroup y (regroup x b) = regroup (fun i => y (x i)) b := by
  refine induction b ?_
  intro P
  exact regroup_atSites P.coeff x y

open Classical in
/-- Grouping along the identity inserts only singleton tuples. -/
theorem regroup_id (b : Classes.{t, max v t, w} I F) : regroup (id : I -> I) b = b := by
  refine induction b ?_
  intro P
  let Q : Presentation.{t, max v t, w} I F := { alphabet := _, coeff := placed P.coeff id }
  let e (i : I) : Equiv (Bundle P.alphabet id i) (P.alphabet i) :=
    { toFun := fun b => b (Subtype.mk i rfl)
      invFun := fun a j => Eq.mpr (congrArg P.alphabet j.property) a
      left_inv := by
        intro b
        funext j
        cases j with
        | mk j hj =>
          change j = i at hj
          subst i
          rfl
      right_inv := fun _ => rfl }
  exact ofEquiv (A := Q) (B := P) e (fun _ => rfl)

/-- The zero class always has zero real logarithm in the auxiliary
    coordinate. Actual prices use bottom for zero. -/
theorem bitPrice_zero (f : RingHom (Classes.{s, v, w} S F) NNReal) (a : Real) :
    bitPrice f a 0 = 0 := by
  rw [bitPrice, map_zero, NNReal.coe_zero, Real.log_zero, mul_zero]

variable {J : Type t} [Fintype J]
    (f : RingHom (Classes.{u, max v t, w} K F) NNReal) (y : J -> K)

/-- A local functional agrees at every class in logarithmic coordinates. -/
def Matches (a : Real) (g : RingHom (Classes.{t, max v t, w} J F) NNReal) : Prop :=
  And (Monotone g) (forall b, bitPrice f a (regroup y b) =
    bitPrice g (labelPrice f a (Set.range y)) b)

/-- One local point matches all classes, including when y has collisions. -/
theorem exists_matches [Nonempty J] (hf : Monotone f) {a : Real} (ha : 0 < a)
    (h : 0 < labelPrice f a (Set.range y)) :
    Exists fun g => Matches.{u, v, w, t} f y a g := by
  have e := exists_regroup_spectrum.{u, max v t, w, t} f y hf ha h
  refine Exists.intro e.choose (And.intro e.choose_spec.1 ?_)
  intro b
  by_cases eq : b = 0
  case neg => exact e.choose_spec.2 b eq
  case pos =>
    rw [eq, bitPrice_zero]
    change a / Real.log 2 * Real.log (placedValue.{u, max v t, w, t} f y 0 : Real) = 0
    rw [map_zero, NNReal.coe_zero, Real.log_zero, mul_zero]

variable {f y} {a : Real} {g : RingHom (Classes.{t, max v t, w} J F) NNReal}

/-- All placements through an intermediate list give exactly the direct
    price, including zero tensors. -/
theorem Matches.price_comp (h : Matches.{u, v, w, t} f y a g) (x : I -> J)
    (T : Tensor F A) :
    placedPrice f a (fun i => y (x i)) T =
      placedPrice g (labelPrice f a (Set.range y)) x T := by
  have c := h.2 (atSites T x)
  rw [regroup_atSites] at c
  simp only [placedPrice, c]

omit [Fintype J] in
/-- When the intermediate scale vanishes, every further placement
    collapses. No point on the intermediate list is required. -/
theorem placedPrice_comp_zero [Finite J] [Nonempty J] (hf : Monotone f) (ha : 0 <= a)
    (h : labelPrice f a (Set.range y) = 0) (x : I -> J) (T : Tensor F A)
    (ht : Not (T = 0)) : placedPrice f a (fun i => y (x i)) T = (0 : Real) := by
  let : Fintype J := Fintype.ofFinite J
  have c : bitPrice f a (regroup y (atSites T x)) = 0 := by
    by_cases e : atSites T x = 0
    case neg => exact bitPrice_regroup_zero f y hf ha h e
    case pos =>
      rw [e]
      change a / Real.log 2 * Real.log (placedValue.{u, max v t, w, t} f y 0 : Real) = 0
      rw [map_zero, NNReal.coe_zero, Real.log_zero, mul_zero]
  rw [regroup_atSites] at c
  rw [placedPrice, ite_eq_right ht, c]

/-- A matched point gives each nonempty label its image price. -/
theorem Matches.label_image (h : Matches.{u, v, w, t} f y a g) (hf : Monotone f)
    (p : J -> Prop) (hp : Exists p) :
    labelPrice f a (readerImage y p) = labelPrice g (labelPrice f a (Set.range y)) p := by
  have e := h.2 (ofTensor (shared F p binaryZero.{max v t}))
  have occ : readerImage y p (y hp.choose) :=
    Exists.intro hp.choose (And.intro hp.choose_spec rfl)
  rw [regroup_shared, bitPrice_shared f hf a _ _ occ, Fintype.card_ulift,
    Fintype.card_ulift, Fintype.card_fin, Nat.cast_two,
    div_self (Real.log_pos (show (1 : Real) < 2 from one_lt_two)).ne', mul_one] at e
  exact e

omit [Fintype I] in
/-- A second restriction sees the same scale as the composed placement. -/
theorem Matches.range_comp [Nonempty I] (h : Matches.{u, v, w, t} f y a g)
    (hf : Monotone f) (x : I -> J) :
    labelPrice f a (Set.range (fun i => y (x i))) =
      labelPrice g (labelPrice f a (Set.range y)) (Set.range x) := by
  let i := Classical.arbitrary I
  have eq : readerImage y (Set.range x) = Set.range (fun i => y (x i)) := by
    funext k
    apply propext
    constructor
    case mp =>
      intro r
      have e := r.choose_spec
      exact Exists.intro e.1.choose ((congrArg y e.1.choose_spec).trans e.2)
    case mpr =>
      intro r
      exact Exists.intro (x r.choose) (And.intro (Exists.intro r.choose rfl) r.choose_spec)
  rw [<- eq]
  exact h.label_image hf _ (Exists.intro (x i) (Exists.intro i rfl))

/-- Two successive restrictions are a restriction along the composite.
    The intermediate placement may identify indices or omit sites. -/
theorem Matches.comp [Nonempty I] (h : Matches.{u, v, w, t} f y a g) (hf : Monotone f)
    (x : I -> J) {l : RingHom (Classes.{t, max v t, w} I F) NNReal}
    (k : Matches.{t, v, w, t} g x (labelPrice f a (Set.range y)) l) :
    Matches.{u, v, w, t} f (fun i => y (x i)) a l := by
  refine And.intro k.1 ?_
  intro b
  rw [<- regroup_comp, h.2, k.2, h.range_comp hf x]

/-- A local point at strictly positive scale is unique. -/
theorem Matches.unique [Nonempty J] (h : Matches.{u, v, w, t} f y a g)
    {l : RingHom (Classes.{t, max v t, w} J F) NNReal}
    (k : Matches.{u, v, w, t} f y a l) (pos : 0 < labelPrice f a (Set.range y)) : g = l := by
  apply RingHom.ext
  intro b
  by_cases z : b = 0
  case pos => rw [z, map_zero, map_zero]
  case neg =>
    have lo (p : RingHom (Classes.{t, max v t, w} J F) NNReal) (hp : Monotone p) :
        0 < (p b : Real) := by
      have q := hp (one_le_of_ne_zero z)
      rw [map_one] at q
      exact NNReal.coe_pos.mpr (zero_lt_one.trans_le q)
    have e := (h.2 b).symm.trans (k.2 b)
    unfold bitPrice at e
    have d := div_pos pos (Real.log_pos (show (1 : Real) < 2 from one_lt_two))
    exact NNReal.eq (Real.log_injOn_pos (lo g h.1) (lo l k.1)
      ((mul_eq_mul_left_iff.mp e).resolve_right d.ne'))

/-- A matched point preserves every pair distance at the occupied scale. -/
theorem Matches.wire (h : Matches.{u, v, w, t} f y a g) (hf : Monotone f) (i j : J) :
    wireDist f a (y i) (y j) = wireDist g (labelPrice f a (Set.range y)) i j := by
  let p := fun b => Or (b = i) (b = j)
  have e := h.label_image hf p (Exists.intro i (Or.inl rfl))
  have eq : readerImage y p = fun k => Or (k = y i) (k = y j) := by
    funext k
    apply propext
    constructor
    case mp =>
      intro t
      rw [<- t.choose_spec.2]
      exact t.choose_spec.1.imp (congrArg y) (congrArg y)
    case mpr =>
      intro t
      exact Or.elim t (fun r => Exists.intro i (And.intro (Or.inl rfl) r.symm))
        (fun r => Exists.intro j (And.intro (Or.inr rfl) r.symm))
  rw [eq] at e
  exact e

/-- A positive final scale suffices for direct and successive restrictions
    to give literally the same local point. -/
theorem Matches.comp_unique [Nonempty I] (h : Matches.{u, v, w, t} f y a g) (hf : Monotone f)
    (x : I -> J) {l d : RingHom (Classes.{t, max v t, w} I F) NNReal}
    (k : Matches.{t, v, w, t} g x (labelPrice f a (Set.range y)) l)
    (m : Matches.{u, v, w, t} f (fun i => y (x i)) a d)
    (pos : 0 < labelPrice f a (Set.range (fun i => y (x i)))) : l = d :=
  (h.comp hf x k).unique m pos

/-- Positive scale on the final image forces positive scale at every
    intermediate stage. The two local points are constructed together. -/
theorem exists_matches_comp [Nonempty I] (hf : Monotone f) (ha : 0 < a)
    (x : I -> J) (pos : 0 < labelPrice f a (Set.range (fun i => y (x i)))) :
    Exists fun p : RingHom (Classes.{t, max v t, w} J F) NNReal =>
      Exists fun q : RingHom (Classes.{t, max v t, w} I F) NNReal =>
        And (Matches f y a p) (And (Matches p x (labelPrice f a (Set.range y)) q)
          (Matches f (fun i => y (x i)) a q)) := by
  let i := Classical.arbitrary I
  let : Nonempty J := Nonempty.intro (x i)
  have up := labelPrice_mono f hf ha.le (p := Set.range (fun j => y (x j)))
    (q := Set.range y) (y (x i)) (Exists.intro i rfl)
    (fun _ e => Exists.intro (x e.choose) e.choose_spec)
  have mid := pos.trans_le up
  have e := exists_matches.{u, v, w, t} f y hf ha mid
  have d := pos.trans_eq (e.choose_spec.range_comp hf x)
  have r := exists_matches.{t, v, w, t} e.choose x e.choose_spec.1 mid d
  exact Exists.intro e.choose (Exists.intro r.choose (And.intro e.choose_spec
    (And.intro r.choose_spec (e.choose_spec.comp hf x r.choose_spec))))

end Classes

end TensorGeometry

end
