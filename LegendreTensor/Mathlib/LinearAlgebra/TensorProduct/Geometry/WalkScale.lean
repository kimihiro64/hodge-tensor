/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelGeometry

/-!
# Bounding the normalization by a walk through all readers

A shared bit can follow any walk that visits every site. The bound
counts every step, even if some sites or links occur repeatedly.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

variable {S : Type} [Fintype S] {F : Type} [Field F]

/-- Length of the walk starting at the first site. -/
def walkLength (d : S -> S -> Real) (a : S) : List S -> Real
  | [] => 0
  | b :: l => d a b + walkLength d b l

variable (f : RingHom (Classes.{0, 0, 0} S F) NNReal)

theorem labelPrice_walk (hf : Monotone f) {w : Real} (hw : 0 <= w)
    (a : S) (l : List S) :
    labelPrice f w (fun s => Membership.mem (a :: l) s) <=
      walkLength (wireDist f w) a l := by
  induction l generalizing a with
  | nil =>
    simpa only [List.mem_singleton, walkLength] using (labelPrice_single f w a).le
  | cons b l ih =>
    let p := fun s => Or (s = a) (s = b)
    let q := fun s => Membership.mem (b :: l) s
    have h := labelPrice_union f hf hw p q b (Or.inr rfl) (by simp [q])
    refine le_trans (labelPrice_mono f hf hw
      (p := fun s => Membership.mem (a :: b :: l) s) a (by simp) ?_)
      (h.trans (add_le_add le_rfl (ih b)))
    intro s hs
    rcases List.mem_cons.mp hs with hsa | hsb
    next => exact Or.inl (Or.inl hsa)
    next => exact Or.inr hsb

/-- A cover by a walk bounds the common scale of the whole point. -/
theorem scale_le_walk (hf : Monotone f) {w : Real} (hw : 0 <= w)
    (a : S) (l : List S) (cover : forall s, Membership.mem (a :: l) s) :
    w <= walkLength (wireDist f w) a l := by
  have h := labelPrice_mono f hf hw (p := fun _ => True)
    (q := fun s => Membership.mem (a :: l) s) a trivial (fun s _ => cover s)
  rw [labelPrice_all] at h
  exact h.trans (labelPrice_walk f hf hw a l)

end
end TensorGeometry.Classes
