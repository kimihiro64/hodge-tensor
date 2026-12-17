/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CutRank
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Spectrum

/-!
# Simultaneous prices for two overlapping shared labels

Two sets of readers cover all sites and have one common site. The common
reader can enforce equality of the two symbols with a single local map.
For proper reader sets, a cut missing the first set on one side attains
the resulting product bound. The alphabet and number of sites are arbitrary.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {S : Type u} {J : Type v} {F : Type w} [Fintype S] [Fintype J] [Field F]

open Classical in
/-- Readers receive the symbol. Every other site receives a fixed basis vector. -/
def shared (F : Type w) [Field F] (p : S -> Prop) (z : J) :
    Tensor F (fun _ : S => J) :=
  push (fun s j => if p s then j else z) (diagonal S F J)

open Classical in
private theorem sum_diagonal (f : (S -> J) -> F) :
    (Finset.univ.sum fun x => f x * diagonal S F J x) =
      Finset.univ.sum fun j => f (fun _ => j) := by
  unfold diagonal
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_ite]

/-- A local map on a product of two full labels sums one column per symbol pair. -/
theorem act_diagonal_pair {X : S -> Type v}
    (f : LocalMap F (fun _ => Prod J J) X) (y : (s : S) -> X s) :
    act f (tensor (diagonal S F J) (diagonal S F J)) y =
      Finset.univ.sum fun i => Finset.univ.sum fun j => kernel f y (fun _ => (i, j)) := by
  classical
  let K := fun (x z : S -> J) => kernel f y (fun s => (x s, z s))
  unfold act
  calc
    _ = Finset.univ.sum (fun a : Prod (S -> J) (S -> J) =>
          K a.1 a.2 * (diagonal S F J a.1 * diagonal S F J a.2)) := by
        apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow S (fun _ => J) (fun _ => J))
        intro x
        rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [<- mul_assoc, sum_diagonal]
      rw [Finset.sum_comm]
      simp only [sum_diagonal]
      rw [Finset.sum_comm]

/-- Exactly one common reader tests equality. Each site reads from a factor
    on which it has the symbol. Every matching pair contributes once. -/
theorem Restricts.diagonal_shared_product (p q : S -> Prop) (z : J) (o : S)
    (ho : p o) (ko : q o) (cover : forall s, Or (p s) (q s)) :
    Restricts (diagonal S F J) (tensor (shared F p z) (shared F q z)) := by
  classical
  let f : LocalMap F (fun _ : S => Prod J J) (fun _ => J) :=
    fun s y x =>
      if s = o then (if x.1 = x.2 then identity F (fun _ => J) s y x.1 else 0)
      else identity F (fun _ => J) s y (if p s then x.1 else x.2)
  refine Exists.intro f ?_
  unfold shared
  rw [<- pushTensor, actPush]
  funext y
  rw [act_diagonal_pair]
  unfold diagonal
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i (fun j _ ne => by
    apply Finset.prod_eq_zero (Finset.mem_univ o)
    simp [f, ho, ko, Ne.symm ne]) (by simp)]
  have eq (s : S) :
      f s (y s) ((if p s then i else z), (if q s then i else z)) =
        identity F (fun _ => J) s (y s) i := by
    by_cases h : s = o
    case pos =>
      subst s
      simp [f, ho, ko]
    case neg =>
      by_cases hp : p s
      case pos => simp [f, h, hp]
      case neg => simp [f, h, hp, (cover s).resolve_left hp]
  unfold kernel
  simp only [eq]
  refine (kernelIdentity F y (fun _ => i)).trans ?_
  split <;> rfl

open Classical in
/-- If no row site sees the label, only the fixed row can be nonzero. -/
theorem shared_cut_le_one (p c : S -> Prop) (z : J)
    (miss : forall s, c s -> Not (p s)) : (flatten c (shared F p z)).rank <= 1 := by
  let e := Equiv.piEquivPiSubtypeProd c (fun _ => J)
  let u : Side c (fun _ => J) := fun _ => z
  let M := flatten c (shared F p z)
  refine le_trans (M.rank_le_card_of_support_subset {u} ?_) (Finset.card_singleton u).le
  intro row hr
  apply Finset.mem_singleton.mpr
  apply Classical.byContradiction
  intro h
  apply Function.mem_support.mp hr
  funext col
  change shared F p z (e.symm (row, col)) = 0
  rw [shared, pushDiagonal]
  apply Finset.sum_eq_zero
  intro j _
  apply ite_eq_right
  intro he
  apply h
  have k := congrArg e he
  rw [e.apply_symm_apply] at k
  have m := congrArg Prod.fst k
  change (fun i : Subtype c => if p i.val then j else z) = row at m
  rw [<- m]
  exact funext (fun i => ite_eq_right (miss i.val i.property))

namespace Classes

/-- Each partial label is an image of the full diagonal of the same size. -/
theorem shared_le_card (p : S -> Prop) (z : J) :
    ofTensor (shared F p z) <= (Fintype.card J : Classes.{u, v, w} S F) := by
  classical
  rw [<- labelCard]
  exact Exists.intro (send F (fun s j => if p s then j else z)) rfl

/-- A lower bound on the product of the two prices in every ordinary spectrum. -/
theorem shared_product_lower (p q : S -> Prop) (z : J) (o : S) (ho : p o) (ko : q o)
    (cover : forall s, Or (p s) (q s)) (f : RingHom (Classes.{u, v, w} S F) NNReal)
    (hf : Monotone f) :
    (Fintype.card J : NNReal) <= f (ofTensor (shared F p z)) * f (ofTensor (shared F q z)) := by
  have h : ofRep (label S F J) <= ofTensor (shared F p z) * ofTensor (shared F q z) :=
    Restricts.diagonal_shared_product p q z o ho ko cover
  have e := hf h
  rwa [map_label, map_mul] at e

/-- If a site misses the first label, a cut at that site attains the lower bound.
    Both values are realized by the same monotone homomorphism. -/
theorem shared_product_witness (F : Type w) [Field F] (p q : S -> Prop) (z : J)
    (o : S) (ho : p o) (ko : q o) (cover : forall s, Or (p s) (q s))
    (t : S) (ht : Not (p t)) :
    Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal => And (Monotone f)
      (And (f (ofTensor (shared F p z)) = 1)
        (f (ofTensor (shared F q z)) = (Fintype.card J : NNReal))) := by
  classical
  let c := fun s => s = t
  have hl : Nonempty (Subtype c) := Nonempty.intro (Subtype.mk t rfl)
  have hr : Nonempty (Subtype (fun s => Not (c s))) :=
    Nonempty.intro (Subtype.mk o (fun h => ht (h.subst ho)))
  let f : RingHom (Classes.{u, v, w} S F) NNReal := cutPoint c hl hr
  have hf : Monotone f := cutPoint_mono c hl hr
  let x := f (ofTensor (shared F p z))
  let y := f (ofTensor (shared F q z))
  let d := (Fintype.card J : NNReal)
  have hd : 0 < d := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (Nonempty.intro z))
  have hx : x <= 1 := by
    have k := shared_cut_le_one (F := F) p c z (fun s e => by
      rw [e]
      exact ht)
    exact Nat.cast_le_one.mpr k
  have hy : y <= d := by
    have l := hf (shared_le_card q z (F := F))
    rw [map_natCast] at l
    exact l
  have low : d <= x * y := shared_product_lower p q z o ho ko cover f hf
  have ly : d <= y := low.trans ((mul_le_mul_of_nonneg_right hx zero_le).trans_eq
    (one_mul y))
  have ey := le_antisymm hy ly
  have lx : 1 <= x := by
    rw [ey] at low
    exact le_of_mul_le_mul_right ((one_mul d).trans_le low) hd
  exact Exists.intro f (And.intro hf (And.intro (le_antisymm hx lx) ey))

/-- With a common reader, a covering pair and a site missing the first label,
    the exact minimum of the product is the alphabet cardinality. -/
theorem shared_product_cap_iff (F : Type w) [Field F] (p q : S -> Prop) (z : J)
    (o : S) (ho : p o) (ko : q o) (cover : forall s, Or (p s) (q s))
    (t : S) (ht : Not (p t)) (b : NNReal) :
    (Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone f) (f (ofTensor (shared F p z)) * f (ofTensor (shared F q z)) <= b))
      <-> (Fintype.card J : NNReal) <= b := by
  constructor
  case mp =>
    intro w
    exact le_trans (shared_product_lower p q z o ho ko cover w.choose w.choose_spec.1)
      w.choose_spec.2
  case mpr =>
    intro hb
    have w := shared_product_witness F p q z o ho ko cover t ht
    refine Exists.intro w.choose (And.intro w.choose_spec.1 ?_)
    rw [w.choose_spec.2.1, w.choose_spec.2.2, one_mul]
    exact hb

open MvPolynomial

/-- A polynomial upper constraint on the product of the two shared-label values. -/
def sharedCap (F : Type w) [Field F] (p q : S -> Prop) (z : J) (b : Real) :
    MvPolynomial (Classes.{u, v, w} S F) Real :=
  C b - X (ofTensor (shared F p z)) * X (ofTensor (shared F q z))

/-- Exact feasibility test for the polynomial obstruction applied to the product cap. -/
theorem shared_cap_certificate_iff [Nonempty S] (F : Type w) [Field F]
    (p q : S -> Prop) (z : J) (o : S) (ho : p o) (ko : q o)
    (cover : forall s, Or (p s) (q s)) (t : S) (ht : Not (p t)) (b : NNReal) :
    Not (PositiveDerivation (SpectralConstraint {sharedCap F p q z b}) (-1)) <->
      (Fintype.card J : NNReal) <= b := by
  rw [<- exists_spectral_iff, <- shared_product_cap_iff F p q z o ho ko cover t ht]
  apply exists_congr
  intro f
  apply and_congr_right
  intro _
  change (forall a, a = sharedCap F p q z b -> 0 <= eval (NNReal.toRealHom.comp f) a) <-> _
  rw [forall_eq, sharedCap, map_sub, eval_C, map_mul, eval_X, eval_X, sub_nonneg]
  exact @NNReal.coe_le_coe (f (ofTensor (shared F p z)) * f (ofTensor (shared F q z))) b

variable [Nonempty S] {G : Set (MvPolynomial (Classes.{u, v, w} S F) Real)}

/-- A derivation of the lower price of any number of full labels of size one. -/
theorem derive_cast_lower (n : Nat) :
    PositiveDerivation (SpectralConstraint G)
      (X (n : Classes.{u, v, w} S F) - C (n : Real)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, map_zero, sub_zero]
    exact .given _ (.pos .zero)
  | succ n ih =>
    let D := PositiveDerivation (SpectralConstraint G)
    have h : D (X ((n : Classes.{u, v, w} S F) + 1) -
        (X (n : Classes.{u, v, w} S F) + X 1)) :=
      .given _ (.pos (.add _ _))
    have u : D (X 1 - 1) := .given _ (.pos .one)
    rw [Nat.cast_succ, Nat.cast_succ, map_add, map_one]
    convert (h.sum ih).sum u using 1
    ring1

/-- Refute a cap below the size of a recoverable diagonal. This certificate
    uses the order, the semiring laws and a single positive scalar multiplier. -/
theorem derive_product_conflict {a b : Classes.{u, v, w} S F} {n : Nat} {r : Real}
    (h : (n : Classes.{u, v, w} S F) <= a * b) (hr : r < n)
    (hg : G (C r - X a * X b)) : PositiveDerivation (SpectralConstraint G) (-1) := by
  let D := PositiveDerivation (SpectralConstraint G)
  have cap : D (C r - X a * X b) := .given _ (.extra hg)
  have prod : D (-(X (a * b) - X a * X b)) := .given _ (.neg (.mul _ _))
  have low : D (X (a * b) - X (n : Classes.{u, v, w} S F)) := .given _ (.order h)
  have k : D (C (r - n)) := by
    rw [map_sub]
    convert ((cap.sum prod).sum low).sum (derive_cast_lower n) using 1
    ring1
  have hp := sub_pos.mpr hr
  have hc : D (C (1 / ((n : Real) - r))) := .scalar _ (one_div_pos.mpr hp).le
  have he : (1 : Real) = 1 / ((n : Real) - r) * (n - r) := (div_eq_iff hp.ne').mp rfl
  have hs := hc.product k
  have e : 1 / ((n : Real) - r) * (r - n) = -1 := by
    rw [<- neg_sub (n : Real) r, mul_neg, <- he]
  rwa [<- map_mul, e, map_neg, map_one] at hs

/-- A product cap below the alphabet size has an explicit
    refutation on any covering pair of labels with a common reader. -/
theorem shared_product_refutation (p q : S -> Prop) (z : J) (o : S)
    (ho : p o) (ko : q o) (cover : forall s, Or (p s) (q s)) {r : Real}
    (hr : r < Fintype.card J) (hg : G (sharedCap F p q z r)) :
    PositiveDerivation (SpectralConstraint G) (-1) := by
  have h : (Fintype.card J : Classes.{u, v, w} S F) <=
      ofTensor (shared F p z) * ofTensor (shared F q z) := by
    rw [<- labelCard]
    exact Restricts.diagonal_shared_product p q z o ho ko cover
  exact derive_product_conflict h hr hg

end Classes

end TensorGeometry

end
