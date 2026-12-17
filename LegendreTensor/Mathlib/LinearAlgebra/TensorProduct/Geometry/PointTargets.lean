/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.BaseChange
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CutRank

/-!
# Existence for a specified target semiring

For field coefficients the hypothesis on the target in spectral_bounds
can be tested exactly. The target preorder need not interact with its
operations except on natural numbers. For a single site the target must
also have idempotent addition. Pulling back the field witnesses gives
the same existence criterion for coefficients admitting a map to a field.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w t r

variable {S : Type u} {R : Type w} {F : Type t} {M : Type r}
    [Fintype S] [CommSemiring R] [Field F] [Semiring M] [Preorder M]

/-- Two inhabited sides give a natural-valued unital homomorphism.
    Its underlying function is the rank of the indicated flattening. -/
def cutNat (p : S -> Prop) (hl : Nonempty (Subtype p))
    (hr : Nonempty (Subtype (fun s => Not (p s)))) :
    RingHom (Classes.{u, v, t} S F) Nat where
  toFun := cutRank p
  map_zero' := by
    apply Nat.cast_injective (R := NNReal)
    rw [Nat.cast_zero]
    exact map_zero (cutPoint p hl hr)
  map_one' := by
    apply Nat.cast_injective (R := NNReal)
    rw [Nat.cast_one]
    exact map_one (cutPoint p hl hr)
  map_add' := by
    intro x y
    apply Nat.cast_injective (R := NNReal)
    rw [Nat.cast_add]
    exact map_add (cutPoint p hl hr) x y
  map_mul' := by
    intro x y
    apply Nat.cast_injective (R := NNReal)
    rw [Nat.cast_mul]
    exact map_mul (cutPoint p hl hr) x y

variable [Nonempty S]

omit [Nonempty S] in
/-- A nonzero coefficient at the unique assignment cannot come from zero. -/
theorem unit_ne_zero [Nontrivial R] :
    Not ((1 : Classes.{u, v, w} S R) = 0) := by
  intro e
  have h : ofRep (Presentation.unit.{u, v, w} S R) <= ofRep (Presentation.empty S R) :=
    le_of_eq e
  rw [ofRep_le] at h
  have a := congrFun h.choose_spec (fun _ => PUnit.unit)
  simp [act, Presentation.empty, Presentation.unit] at a

open Classical in
/-- With an idempotent target unit, the nonzero indicator is a morphism. -/
def supportPoint (he : (1 : M) + 1 = 1) :
    RingHom (Classes.{u, v, t} S F) M where
  toFun x := if x = 0 then 0 else 1
  map_zero' := ite_eq_left rfl
  map_one' := ite_eq_right unit_ne_zero
  map_add' := by
    intro x y
    by_cases hx : x = 0
    case pos => simp [hx]
    by_cases hy : y = 0
    case pos => simp [hy]
    have h : Not (x + y = 0) := by
      intro e
      have l := addMono (le_refl x) (zero_le_class y)
      rw [add_zero, e] at l
      exact hx (le_antisymm l (zero_le_class x))
    simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_right h, he]
  map_mul' := by
    intro x y
    by_cases hx : x = 0
    case pos => simp [hx]
    by_cases hy : y = 0
    case pos => simp [hy]
    have h : Not (x * y = 0) := by
      intro e
      have l := mulMono (one_le_of_ne_zero hx) (one_le_of_ne_zero hy)
      rw [one_mul, e] at l
      exact unit_ne_zero (le_antisymm l (zero_le_class _))
    simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_right h, one_mul]

/-- Monotonicity of the indicator only uses the order of zero and one. -/
theorem supportPoint_mono (he : (1 : M) + 1 = 1) (h : (0 : M) <= 1) :
    Monotone (supportPoint.{u, v, t, r} (S := S) (F := F) he) := by
  classical
  intro x y l
  change (if x = 0 then (0 : M) else 1) <= (if y = 0 then 0 else 1)
  by_cases hy : y = 0
  case pos =>
    subst y
    rw [le_antisymm l (zero_le_class x)]
  rw [ite_eq_right hy]
  split
  next => exact h
  next => exact le_rfl

/-- The natural numbers in the target have to be ordered compatibly.
    At one site the equality is algebraic even for a mere preorder. -/
theorem target_necessary (f : RingHom (Classes.{u, v, w} S R) M) (hf : Monotone f) :
    And (Monotone (fun n : Nat => (n : M))) (Or (Nontrivial S) ((1 : M) + 1 = 1)) := by
  constructor
  case left =>
    intro n k h
    have l : (n : Classes.{u, v, w} S R) <= k := by
      have e := Nat.exists_eq_add_of_le h
      rw [e.choose_spec, Nat.cast_add]
      simpa only [add_zero] using addMono (le_refl (n : Classes.{u, v, w} S R))
        (zero_le_class (e.choose : Classes.{u, v, w} S R))
    simpa only [map_natCast] using hf l
  case right =>
    apply or_iff_not_imp_left.mpr
    intro hs
    have z := not_nontrivial_iff_subsingleton.mp hs
    let : Unique S := { default := Classical.arbitrary S, uniq := fun _ => z.elim _ _ }
    have h : (1 : Classes.{u, v, w} S R) + 1 = 1 := by
      apply le_antisymm
      next =>
        have l := label_le_one_of_unique (S := S) (R := R) (Sum PUnit.{v+1} PUnit.{v+1})
        rw [labelCard, Fintype.card_sum, Fintype.card_punit, Nat.cast_add, Nat.cast_one] at l
        exact l
      next =>
        simpa only [add_zero] using addMono (le_refl (1 : Classes.{u, v, w} S R))
          (zero_le_class (1 : Classes.{u, v, w} S R))
    simpa only [map_one, map_add] using congrArg f h

/-- Exact existence for every target allowed in spectral_bounds. -/
theorem exists_map_iff_target :
    (Exists fun f : RingHom (Classes.{u, v, t} S F) M => Monotone f) <->
      And (Monotone (fun n : Nat => (n : M))) (Or (Nontrivial S) ((1 : M) + 1 = 1)) := by
  constructor
  case mp => exact fun h => target_necessary h.choose h.choose_spec
  case mpr =>
    intro h
    rcases h.2 with hs | he
    case inl =>
      have w := hs.exists_pair_ne
      let p := fun s => s = w.choose
      have hl : Nonempty (Subtype p) := Nonempty.intro (Subtype.mk w.choose rfl)
      have hr : Nonempty (Subtype (fun s => Not (p s))) :=
        Nonempty.intro (Subtype.mk w.choose_spec.choose w.choose_spec.choose_spec.symm)
      refine Exists.intro ((Nat.castRingHom M).comp (cutNat p hl hr)) ?_
      exact fun _ _ l => h.1 (cutRank_mono p l)
    case inr =>
      have a := h.1 (Nat.zero_le 1)
      simp only [Nat.cast_zero, Nat.cast_one] at a
      exact Exists.intro (supportPoint he) (supportPoint_mono he a)

/-- The criterion is unchanged whenever the coefficients have a map
    into a field. Injectivity of the coefficient map is unnecessary. -/
theorem exists_map_iff_of_field_map (a : RingHom R F) :
    (Exists fun f : RingHom (Classes.{u, v, w} S R) M => Monotone f) <->
      And (Monotone (fun n : Nat => (n : M))) (Or (Nontrivial S) ((1 : M) + 1 = 1)) := by
  constructor
  case mp => exact fun h => target_necessary h.choose h.choose_spec
  case mpr =>
    intro h
    have e := (exists_map_iff_target.{u, v, t, r} (S := S) (F := F) (M := M)).mpr h
    exact Exists.intro (e.choose.comp (baseChange a)) (e.choose_spec.comp (baseChange_mono a))

/-- Every nontrivial commutative ring has a residue field. -/
theorem exists_map_iff_ring {A : Type w} [CommRing A] [Nontrivial A] :
    (Exists fun f : RingHom (Classes.{u, v, w} S A) M => Monotone f) <->
      And (Monotone (fun n : Nat => (n : M))) (Or (Nontrivial S) ((1 : M) + 1 = 1)) := by
  have m := Ideal.exists_maximal A
  let := m.choose_spec
  let := Ideal.Quotient.field m.choose
  exact exists_map_iff_of_field_map (Ideal.Quotient.mk m.choose)

end TensorGeometry.Classes

end
