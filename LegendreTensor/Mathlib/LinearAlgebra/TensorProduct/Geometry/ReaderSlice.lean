/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelNetwork
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PartitionDiagonal

/-!
# Partition costs after retaining a set of readers

Select the padding coordinate at each site outside the reader set.
Every cut splitting the readers induces a proper cut of the retained
tensor. The diagonal test on those sites therefore controls a sum
even if each summand uses a different separating cut.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {S : Type u} {F : Type w} [Field F] {J : Type v}

open Classical in
/-- Fix all nonreader coordinates at the same padding symbol. -/
def readerSlice (p : S -> Prop) (z : J) (A : Tensor F (fun _ : S => J)) :
    Tensor F (fun _ : Subtype p => J) :=
  fun x => A (fun s => if h : p s then x (Subtype.mk s h) else z)

variable [Fintype S] [Fintype J]

open Classical in
/-- Removing the padding from a shared label gives a full diagonal. -/
theorem readerSlice_shared (p : S -> Prop) (z : J) :
    readerSlice p z (shared F p z) = diagonal (Subtype p) F J := by
  funext x
  rw [readerSlice, shared, pushDiagonal, diagonal]
  apply Finset.sum_congr rfl
  intro j _
  have h : (fun s => if p s then j else z) =
      (fun s => if hs : p s then x (Subtype.mk s hs) else z) <->
      (fun _ : Subtype p => j) = x := by
    constructor
    next =>
      intro e
      funext i
      simpa [i.property] using congrFun e i.val
    next =>
      intro e
      rw [<- e]
      funext s
      by_cases t : p s <;> simp [t]
  by_cases e : (fun _ : Subtype p => j) = x <;> simp [h, e]

omit [Field F] [Fintype S] [Fintype J] in
open Classical in
/-- On each side of an induced cut this is a submatrix selection. -/
theorem readerSlice_submatrix (p c : S -> Prop) (z : J) (A : Tensor F (fun _ : S => J)) :
    let d := fun s : Subtype p => c s.val
    Exists fun row => Exists fun col =>
      flatten d (readerSlice p z A) = (flatten c A).submatrix row col := by
  classical
  let d := fun s : Subtype p => c s.val
  let row (x : Side d (fun _ => J)) : Side c (fun _ => J) :=
    fun i => if h : p i.val then x (Subtype.mk (Subtype.mk i.val h) i.property) else z
  let col (x : Side (fun s => Not (d s)) (fun _ => J)) :
      Side (fun s => Not (c s)) (fun _ => J) :=
    fun i => if h : p i.val then x (Subtype.mk (Subtype.mk i.val h) i.property) else z
  have entry (x : Subtype p -> J) :
      (flatten c A).submatrix row col (fun i => x i.val) (fun j => x j.val) =
        readerSlice p z A x := flatten_split c A
          (fun s => if h : p s then x (Subtype.mk s h) else z)
  have eq : flatten d (readerSlice p z A) = (flatten c A).submatrix row col := by
    apply Matrix.ext
    intro i j
    let e := Equiv.piEquivPiSubtypeProd d (fun _ => J)
    have step (x) : (flatten c A).submatrix row col (e x).1 (e x).2 = readerSlice p z A x :=
      entry x
    have h := step (e.symm (i, j))
    rw [e.apply_symm_apply] at h
    exact h.symm
  exact Exists.intro row (Exists.intro col eq)

namespace Classes

variable {p : S -> Prop} {a b : Classes.{u, v, w} S F} {m n : Nat}

open Classical in
/-- A partition bound after arbitrary local restriction and removal
of all nonreaders. -/
def ReaderBound (p : S -> Prop) (a : Classes.{u, v, w} S F) (n : Nat) : Prop :=
  forall (J : Type v) [Fintype J] (z : J) (A : Tensor F (fun _ : S => J)), ofTensor A <= a ->
    PartitionBound (ofTensor (readerSlice p z A)) n

open Classical in
private theorem cut_tensor (c : S -> Prop) (A : Tensor F (fun _ : S => J)) :
    cutRank c (ofTensor A) = (flatten c A).rank := rfl

/-- A separating cut can pay for the entire bound. -/
theorem readerBound_cut (c : S -> Prop) (h : SplitsReaders c p) (a : Classes.{u, v, w} S F) :
    ReaderBound p a (cutRank c a) := by
  classical
  let d := fun i : Subtype p => c i.val
  have l : Nonempty (Subtype d) :=
    Nonempty.intro (Subtype.mk (Subtype.mk h.1.choose h.1.choose_spec.1) h.1.choose_spec.2)
  have r : Nonempty (Subtype (fun i => Not (d i))) :=
    Nonempty.intro (Subtype.mk (Subtype.mk h.2.choose h.2.choose_spec.1) h.2.choose_spec.2)
  intro K _ z T le L _ U lu
  have sub : cutRank d (ofTensor (readerSlice p z T)) <= cutRank c (ofTensor T) := by
    rw [cut_tensor, cut_tensor]
    have e := readerSlice_submatrix p c z T
    rw [e.choose_spec.choose_spec]
    -- Use the equality instance chosen by cutRank for the abstract site type.
    let : DecidableEq (Subtype p) := fun a b => Classical.propDecidable (a = b)
    exact Matrix.rank_submatrix_le _ _ _
  have lim := sub.trans (cutRank_mono c le)
  have e := partitionBound_cut d l r (ofTensor (readerSlice p z T)) L U lu
  exact Exists.intro e.choose (And.intro (e.choose_spec.1.trans lim) e.choose_spec.2)

/-- Costs add even for summands charged across different proper cuts. -/
theorem ReaderBound.add (ha : ReaderBound p a m) (hb : ReaderBound p b n) :
    ReaderBound p (a+b) (m+n) := by
  classical
  revert ha hb
  refine induction a ?_
  intro A
  refine induction b ?_
  intro B ha hb K _ z T ex
  change Restricts T (direct A.coeff B.coeff) at ex
  let f := ex.choose
  let L := act (fun s j k => f s j (Sum.inl k)) A.coeff
  let R := act (fun s j k => f s j (Sum.inr k)) B.coeff
  have eq : L + R = T := (actDirect f A.coeff B.coeff).symm.trans ex.choose_spec
  have l := ha K z L (Exists.intro (fun s j k => f s j (Sum.inl k)) rfl)
  have r := hb K z R (Exists.intro (fun s j k => f s j (Sum.inr k)) rfl)
  rw [<- eq]
  intro J _ U lu
  exact (l.add r) J U (lu.trans (show ofTensor (readerSlice p z (L+R)) <=
    ofTensor (readerSlice p z L) + ofTensor (readerSlice p z R) from
      Restricts.addDirect (readerSlice p z L) (readerSlice p z R)))

/-- A recovered label with at least two readers costs its entire alphabet. -/
theorem ReaderBound.shared_le [Nontrivial (Subtype p)] (h : ReaderBound p a n) (z : J)
    (le : ofTensor (shared F p z) <= a) : Fintype.card J <= n := by
  classical
  have b := h J z _ le
  rw [readerSlice_shared] at b
  exact b.diagonal_le (labelCard (Subtype p) F J).symm.le

end Classes

end TensorGeometry

end
