/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SegmentPrice

/-!
# Adding a triangle to a finite set of readers

The sum of a triangle and its reflection is the sum of its three
oriented edges as two-point sets. A bound on the price of each
orientation at every positive scale therefore gives a two-sided
bound on the increment. Repeated vertices are allowed.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open scoped Pointwise

universe u v w

variable {X : Type u} [NormedAddCommGroup X] [DecidableEq X]

/-- The finite set of three vertices. -/
def tripleSet (x y z : X) : Finset X := insert x (insert y {z})

private theorem sum_split (s : Finset X) (x : X) (t : Finset X) :
    s + insert x t = Union.union (s.image (fun v => v+x)) (s+t) := by
  have h : s + {x} = s.image (fun v => v+x) := by
    ext p
    simp only [Finset.mem_add, Finset.mem_singleton, exists_eq_left, Finset.mem_image]
  rw [<- h, <- Finset.add_union, Finset.singleton_union]

private theorem sum_last (s : Finset X) (x : X) :
    s + {x} = s.image (fun v => v+x) := by
  ext p
  simp only [Finset.mem_add, Finset.mem_singleton, exists_eq_left, Finset.mem_image]

/-- The set equality already holds on the finite lists of vertices.
    No convex closure or nondegeneracy is necessary. -/
theorem tripleSet_difference (x y z : X) :
    tripleSet x y z + tripleSet (-x) (-y) (-z) =
      ((insert (x-y) {0} : Finset X) + insert (y-z) {0}) + insert (z-x) {0} := by
  ext p
  simp only [tripleSet, sum_split, sum_last, Finset.image_union, Finset.image_insert,
    Finset.image_singleton, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    <- sub_eq_add_neg, sub_add_sub_cancel, sub_add_sub_cancel', sub_self, zero_add, add_zero]
  tauto

variable [NormedSpace Real X] {F : Type w} [Field F]
    {a : Subtype (@IsSiteSet X) -> Real}
    {P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal}
    (L : Type v) [Fintype L] [Nonempty L]

/-- The two opposite triangles together have an exact increment
    equal to their common perimeter. -/
theorem IsSpectralSystem.reader_triangle_pair (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) {s : Finset X} (hs : s.Nonempty) (x y z : X) :
    readerCost a P L (s + (tripleSet x y z + tripleSet (-x) (-y) (-z))) =
      readerCost a P L s + (dist x y + dist y z + dist z x) := by
  have h (v : X) : (insert v {0} : Finset X).Nonempty := Finset.insert_nonempty _ _
  have h1 := Finset.add_nonempty.mpr (And.intro hs (h (x-y)))
  have h2 := Finset.add_nonempty.mpr (And.intro h1 (h (y-z)))
  rw [tripleSet_difference, <- add_assoc, <- add_assoc,
    H.reader_add_pair L size h2, H.reader_add_pair L size h1, H.reader_add_pair L size hs,
    dist_zero_right, dist_zero_right, dist_zero_right,
    dist_eq_norm_sub x, dist_eq_norm_sub y, dist_eq_norm_sub z, add_assoc, add_assoc, add_assoc]

/-- Each dilated orientation supplies one side of the interval.
    The lower bound preserves the full contribution of a reflected
    triangle before subtracting its price allowance. -/
theorem IsSpectralSystem.reader_triangle_bounds (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2) {s : Finset X} (hs : s.Nonempty)
    (x y z : X) (u v : Real)
    (front : forall r : Real, 0 < r ->
      readerCost a P L ((tripleSet x y z).image (fun p => HSMul.hSMul r p)) <= r * u)
    (back : forall r : Real, 0 < r ->
      readerCost a P L ((tripleSet (-x) (-y) (-z)).image (fun p => HSMul.hSMul r p)) <= r * v) :
    let d := readerCost a P L (s + tripleSet x y z) - readerCost a P L s
    dist x y + dist y z + dist z x - v <= d /\ d <= u := by
  have ht (p q r : X) : (tripleSet p q r).Nonempty := Finset.insert_nonempty _ _
  have right := (H.reader_sum_iff L (ht x y z) u).mpr front s hs
  have left := (H.reader_sum_iff L (ht (-x) (-y) (-z)) v).mpr back _
    (Finset.add_nonempty.mpr (And.intro hs (ht x y z)))
  rw [add_assoc, H.reader_triangle_pair L size hs] at left
  refine And.intro ?_ right
  linarith only [left]

/-- A uniform half-perimeter upper bound on three readers forces
    exact addition of the half-perimeter to any nonempty base set. -/
theorem IsSpectralSystem.reader_add_triangle_of_bound (H : IsSpectralSystem a P)
    (size : Fintype.card L = 2)
    (cap : forall x y z : X,
      2 * readerCost a P L (tripleSet x y z) <= dist x y + dist y z + dist z x)
    {s : Finset X} (hs : s.Nonempty) (x y z : X) :
    readerCost a P L (s + tripleSet x y z) =
      readerCost a P L s + (dist x y + dist y z + dist z x) / 2 := by
  have row (p q w : X) (r : Real) (hr : 0 < r) :
      readerCost a P L ((tripleSet p q w).image (fun a => HSMul.hSMul r a)) <=
        r * ((dist p q + dist q w + dist w p) / 2) := by
    have d (i j : X) : dist (HSMul.hSMul r i) (HSMul.hSMul r j) = r * dist i j := by
      rw [dist_eq_norm_sub, <- smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        dist_eq_norm_sub]
    have h := cap (HSMul.hSMul r p) (HSMul.hSMul r q) (HSMul.hSMul r w)
    rw [d, d, d] at h
    unfold tripleSet at h
    simp only [tripleSet, Finset.image_insert, Finset.image_singleton]
    linarith only [h]
  have flipped := row (-x) (-y) (-z)
  simp only [dist_neg_neg] at flipped
  have b := H.reader_triangle_bounds L size hs x y z _ _ (row x y z) flipped
  linarith only [b.1, b.2]

end TensorGeometry.Classes

end
