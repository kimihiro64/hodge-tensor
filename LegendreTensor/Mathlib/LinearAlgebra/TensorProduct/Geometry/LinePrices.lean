/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.GaussianUpper
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MarkedPrices

/-!
# One spectral point for every set of readers on a line

Mark the label on the two extreme sites for full price. The triangle
inequality forces all intermediate pairs to reach their exact distance.
Taking extreme readers of each set handles gaps and ties. The same point
is dominated by the Gaussian bound on every tensor.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

namespace WeightedCut

open Classes

universe u v z

variable {S : Type u} [Fintype S] [DecidableEq S] {F : Type z} [Field F]
    (x : S -> Real) {f : RingHom (Classes.{u, v, z} S F) NNReal}

open Classical in
private theorem pair_le (h : Below side (gaussianWeight x) f) (i j : S) (ord : x i <= x j) :
    wireDist f (Finset.univ.sum (gaussianWeight x)) i j <= x j - x i := by
  refine h.line_le x (fun s => Or (s = i) (s = j)) (Exists.intro i (Or.inl rfl)) ?_
  intro s hs
  rcases hs with l | r
  next => rw [l]; exact And.intro le_rfl ord
  next => rw [r]; exact And.intro ord le_rfl

open Classical in
/-- Saturation of one pair propagates to every subinterval. -/
theorem Below.between_eq (h : Below side (gaussianWeight x) f) {a b : S}
    (endpoints : wireDist f (Finset.univ.sum (gaussianWeight x)) a b = x b - x a)
    {i j : S} (l : x a <= x i) (m : x i <= x j) (r : x j <= x b) :
    wireDist f (Finset.univ.sum (gaussianWeight x)) i j = x j - x i := by
  classical
  have pos : 0 <= Finset.univ.sum (gaussianWeight x) :=
    Finset.sum_nonneg fun t _ => gaussianWeight_nonneg x t
  have s := wireDist_triangle f h.1 pos a i b
  have t := wireDist_triangle f h.1 pos i j b
  have u := pair_le x h a i l
  have v := pair_le x h j b r
  exact le_antisymm (pair_le x h i j m) (by linarith only [s, t, u, v, endpoints])

open Classical in
/-- A mark on two extreme sites is enough to price every nonempty set of
readers, including proper subsets of the sites at a repeated position. -/
theorem Below.reader_span (h : Below side (gaussianWeight x) f) {a b : S}
    (left : forall s, x a <= x s) (right : forall s, x s <= x b)
    (endpoints : wireDist f (Finset.univ.sum (gaussianWeight x)) a b = x b - x a)
    (I : Finset S) (ne : I.Nonempty) :
    labelPrice f (Finset.univ.sum (gaussianWeight x)) (fun s => Membership.mem I s) =
      I.sup' ne x - I.inf' ne x := by
  classical
  have pos : 0 <= Finset.univ.sum (gaussianWeight x) :=
    Finset.sum_nonneg fun t _ => gaussianWeight_nonneg x t
  have l := Finset.exists_mem_eq_inf' ne x
  have r := Finset.exists_mem_eq_sup' ne x
  have bound := h.line_le x (fun s => Membership.mem I s) ne
    (l := I.inf' ne x) (r := I.sup' ne x)
    (fun i hi => And.intro (Finset.inf'_le x hi) (Finset.le_sup' x hi))
  refine le_antisymm bound ?_
  have order : x l.choose <= x r.choose :=
    (Finset.le_sup' x l.choose_spec.1).trans r.choose_spec.2.le
  have d := h.between_eq x endpoints (left _) order (right _)
  rw [l.choose_spec.2, r.choose_spec.2, <- d]
  exact wireDist_le_labelPrice f h.1 pos _ l.choose_spec.1 r.choose_spec.1

variable [Nontrivial S]

open Classical in
/-- A common point below all weighted cut prices, exact on every
nonempty set of readers, over any coefficient field. -/
theorem exists_line_below :
    Exists fun f : RingHom (Classes.{u, v, z} S F) NNReal =>
      And (Below side (gaussianWeight x) f)
        (forall (I : Finset S) (ne : I.Nonempty),
          labelPrice f (Finset.univ.sum (gaussianWeight x)) (fun s => Membership.mem I s) =
            I.sup' ne x - I.inf' ne x) := by
  classical
  have lo := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  have hi := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  let a := lo.choose
  let b := hi.choose
  have left (i : S) : x a <= x i :=
    lo.choose_spec.2.ge.trans (Finset.inf'_le x (Finset.mem_univ _))
  have right (i : S) : x i <= x b :=
    (Finset.le_sup' x (Finset.mem_univ _)).trans hi.choose_spec.2.le
  let M := Finset.univ.sum (gaussianWeight x)
  have width : M = x b - x a := by
    unfold M
    rw [gaussian_total, line_width, lo.choose_spec.2, hi.choose_spec.2]
  have pos : 0 <= M := (sub_nonneg.mpr (left b)).trans width.ge
  have choice : Exists fun g : RingHom (Classes.{u, v, z} S F) NNReal =>
      And (Below side (gaussianWeight x) g) (wireDist g M a b = M) := by
    rcases eq_or_lt_of_le pos with zero | strict
    next =>
      have e := exists_gaussian_below.{u, v, z} (F := F) x
      refine Exists.intro e.choose (And.intro e.choose_spec ?_)
      simp [wireDist, labelPrice, bitPrice, <- zero]
    next =>
      let p := fun s => Or (s = a) (s = b)
      have pm : mass side (gaussianWeight x) p = M := by
        have pair : p = fun s => Membership.mem ({a, b} : Finset S) s := by
          funext s
          simp [p]
        rw [pair, pair_mass, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (left b))]
        exact width.symm
      exact (exists_full_iff proper_side (gaussianWeight_nonneg x) strict p
        (Exists.intro a (Or.inl rfl))).mpr ((full_mass_iff (gaussianWeight_nonneg x) p).mp pm)
  exact Exists.intro choice.choose (And.intro choice.choose_spec.1
    (choice.choose_spec.1.reader_span x left right (choice.choose_spec.2.trans width)))

/-- On the real line one ordinary point gives the Gaussian upper
inequality on every tensor and the exact span rule on every shared
label, with no condition on the intervening readers. -/
theorem exists_line_point :
    Exists fun g : RingHom (Classes.{u, v, 0} S Real) NNReal =>
      And (Monotone g) (And
        (forall {X : S -> Type v} [forall s, Fintype (X s)] (A : Tensor Real X),
          gaussianWidth x Finset.univ Finset.univ_nonempty * Real.log (g (ofTensor A) : Real) <=
            gaussianPrice x A)
        (forall (I : Finset S) (ne : I.Nonempty) {J : Type v} [Fintype J] (j : J),
          bitPrice g (gaussianWidth x Finset.univ Finset.univ_nonempty)
              (ofTensor (shared Real (fun s => Membership.mem I s) j)) =
            (I.sup' ne x - I.inf' ne x) * (Real.log (Fintype.card J) / Real.log 2))) := by
  classical
  have e := exists_line_below.{u, v, 0} (F := Real) x
  refine Exists.intro e.choose (And.intro e.choose_spec.1.1 (And.intro ?_ ?_))
  next =>
    intro X fin A
    exact e.choose_spec.1.gaussian_upper A
  next =>
    intro I ne J fin j
    rw [<- gaussian_total, bitPrice_shared _ e.choose_spec.1.1 _ _ ne.choose ne.choose_spec j,
      e.choose_spec.2 I ne]

end WeightedCut

end TensorGeometry

end
