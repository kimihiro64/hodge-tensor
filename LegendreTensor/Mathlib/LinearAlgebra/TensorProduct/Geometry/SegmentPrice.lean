/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MinkowskiPrice
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TangentWidth

/-!
# The exact price of adding a segment

The two endpoints of a segment give the upper bound at every scale.
For the lower bound, chain translates of the old readers and keep the
entire price of each common translate. Homogeneity of the system is
not required.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open scoped Pointwise

universe u v w

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace Real X]
    [DecidableEq X] {F : Type w} [Field F]
    {a : Subtype (@IsSiteSet X) -> Real}
    {P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal}
    (L : Type v) [Fintype L] [Nonempty L]

omit [NormedSpace Real X] in
/-- A chain of two reader sets may retain the entire price of a
    nonempty middle set, including all its shared readers. -/
theorem IsSpectralSystem.reader_chain (H : IsSpectralSystem a P) (s t u : Finset X)
    (ht : t.Nonempty) (hu : u.Nonempty) :
    readerCost a P L (Union.union s u) + readerCost a P L t <=
      readerCost a P L (Union.union s t) + readerCost a P L (Union.union t u) := by
  have common : t <= Inter.inter (Union.union s t) (Union.union t u) :=
    Finset.subset_inter Finset.subset_union_right Finset.subset_union_left
  have outer : Union.union s u <= Union.union (Union.union s t) (Union.union t u) :=
    Finset.union_subset_union Finset.subset_union_left Finset.subset_union_right
  have h := H.reader_submodular L _ _ (ht.mono common)
  exact (add_le_add (H.reader_mono L (hu.mono Finset.subset_union_right) outer)
    (H.reader_mono L ht common)).trans h

omit [NormedSpace Real X] in
private theorem right_singleton (s : Finset X) (x : X) :
    s + {x} = s.image (fun y => y+x) := by
  ext z
  simp only [Finset.mem_add, Finset.mem_singleton, exists_eq_left, Finset.mem_image]

omit [NormedSpace Real X] in
private theorem right_pair (s : Finset X) (x y : X) :
    s + insert x {y} = Union.union (s+{x}) (s+{y}) := by
  have eq : insert x ({y} : Finset X) = Union.union ({x} : Finset X) {y} := by
    rw [Finset.singleton_union]
  rw [eq, Finset.add_union]

theorem IsSpectralSystem.reader_add_singleton (H : IsSpectralSystem a P)
    {s : Finset X} (hs : s.Nonempty) (x : X) :
    readerCost a P L (s+{x}) = readerCost a P L s := by
  rw [right_singleton, H.reader_translate L hs]

private theorem shift_pair (H : IsSpectralSystem a P) {s : Finset X}
    (hs : s.Nonempty) (x y : X) :
    readerCost a P L (s + insert (x+y) {y}) = readerCost a P L (s + insert x {0}) := by
  have ne := Finset.add_nonempty.mpr (And.intro hs (Finset.insert_nonempty x {0}))
  have e : (insert x {0} : Finset X) + {y} = insert (x+y) {y} := by
    rw [right_singleton, Finset.image_insert, Finset.image_singleton, zero_add]
  rw [<- e, <- add_assoc, H.reader_add_singleton L ne]

private theorem chain_step (H : IsSpectralSystem a P) {s : Finset X}
    (hs : s.Nonempty) (x y : X) :
    readerCost a P L (s + insert (x+y) {0}) + readerCost a P L s <=
      readerCost a P L (s + insert x {0}) + readerCost a P L (s + insert y {0}) := by
  have nonempty (v : X) := Finset.add_nonempty.mpr (And.intro hs (Finset.singleton_nonempty v))
  have h := H.reader_chain L (s+{x+y}) _ _ (nonempty y) (nonempty 0)
  rw [<- right_pair, <- right_pair, <- right_pair, H.reader_add_singleton L hs,
    shift_pair L H hs] at h
  exact h

/-- The extreme readers are separated by n times the original length.
    Each new step costs at most the same single increment. -/
theorem IsSpectralSystem.segment_chain (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) {s : Finset X} (hs : s.Nonempty) (v : X) (n : Nat) :
    (n : Real) * Norm.norm v <= readerCost a P L s + (n : Real) *
      (readerCost a P L (s + insert v {0}) - readerCost a P L s) := by
  let C := fun x => readerCost a P L (s + insert x {0})
  let D := C v - readerCost a P L s
  have iter (m : Nat) :
      C (HSMul.hSMul (m : Real) v) <= readerCost a P L s + (m : Real) * D := by
    induction m with
    | zero =>
      unfold C
      rw [Nat.cast_zero, zero_smul, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
        H.reader_add_singleton L hs, zero_mul, add_zero]
    | succ m ih =>
      rw [Nat.cast_succ, add_smul, one_smul, add_mul, one_mul]
      have step := chain_step L H hs (HSMul.hSMul (m : Real) v) v
      unfold D C at *
      linarith only [step, ih]
  let w := HSMul.hSMul (n : Real) v
  let z := hs.choose
  have sub : (insert (z+w) {z} : Finset X) <= s + insert w {0} := by
    intro p hp
    rcases Finset.mem_insert.mp hp with e | h
    case inl =>
      rw [e]
      exact Finset.add_mem_add hs.choose_spec (Finset.mem_insert_self _ _)
    case inr =>
      rw [Finset.mem_singleton.mp h]
      have u : Membership.mem (s + insert w {0}) (z+0) :=
        Finset.add_mem_add hs.choose_spec (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rwa [add_zero] at u
  have lower := H.reader_mono L (Finset.insert_nonempty _ _) sub
  rw [H.reader_pair L size, add_comm z w, dist_add_self_left] at lower
  have eq : Norm.norm w = (n : Real) * Norm.norm v := by
    unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  exact (eq.symm.trans_le lower).trans (iter n)

private theorem segment_lower (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) {s : Finset X} (hs : s.Nonempty) (v : X) :
    Norm.norm v <= readerCost a P L (s + insert v {0}) - readerCost a P L s := by
  by_contra! h
  let gap := Norm.norm v - (readerCost a P L (s + insert v {0}) - readerCost a P L s)
  have pos : 0 < gap := sub_pos.mpr h
  have e := exists_nat_gt (readerCost a P L s / gap)
  have bad := mul_lt_mul_of_pos_right e.choose_spec pos
  have cancel : readerCost a P L s / gap * gap = readerCost a P L s :=
    ((div_eq_iff pos.ne').mp rfl).symm
  rw [cancel] at bad
  unfold gap at bad
  linarith only [bad, H.segment_chain L size hs v e.choose]

/-- Adding the two endpoints increases the binary reader cost by
    exactly their distance. This includes coincident endpoints. -/
theorem IsSpectralSystem.reader_add_pair (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) {s : Finset X} (hs : s.Nonempty) (x y : X) :
    readerCost a P L (s + insert x {y}) = readerCost a P L s + dist x y := by
  have eq := shift_pair L H hs (x-y) y
  rw [sub_add_cancel] at eq
  rw [eq, dist_eq_norm_sub]
  let v := x-y
  have high : readerCost a P L (s + insert v {0}) - readerCost a P L s <= Norm.norm v := by
    refine (H.reader_sum_iff L (Finset.insert_nonempty v {0}) (Norm.norm v)).mpr ?_ s hs
    intro r hr
    rw [Finset.image_insert, Finset.image_singleton, smul_zero, H.reader_pair L size,
      dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  linarith only [high, segment_lower L H size hs v]

end TensorGeometry.Classes

end
