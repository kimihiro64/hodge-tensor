/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Extending a map of kernels versus lifting a map of quotients

Consider two exact rows A -> E -> F and K -> W -> Z. Given a map
of rows, the map A -> K extends to E exactly when the map F -> Z
lifts to W. For a prescribed quotient map, one only needs to test
extension on maps that kill the relations among the generators A.
-/

set_option autoImplicit false

open CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Balanced C]
  {A E F K W Z : C} {d : Quiver.Hom A E} {p : Quiver.Hom E F}
  {k : Quiver.Hom K W} {q : Quiver.Hom W Z}
  {dp : CategoryStruct.comp d p = 0} {kq : CategoryStruct.comp k q = 0}
  (left : (mk d p dp).Exact) (right : (mk k q kq).Exact)
  [Epi p] [Mono k]

include left right in
/-- The two outside lifting problems for one map of exact rows are
equivalent. No monomorphism on the upper left is required. -/
theorem extend_iff_lift_quotient (a : Quiver.Hom A K) (b : Quiver.Hom E W)
    (t : Quiver.Hom F Z) (ha : CategoryStruct.comp a k = CategoryStruct.comp d b)
    (ht : CategoryStruct.comp b q = CategoryStruct.comp p t) :
    (exists e : Quiver.Hom E K, CategoryStruct.comp d e = a) <->
      exists w : Quiver.Hom F W, CategoryStruct.comp w q = t := by
  constructor
  next =>
    intro h
    refine h.elim fun e he => ?_
    have zero : CategoryStruct.comp d (b - CategoryStruct.comp e k) = 0 := by
      rw [Preadditive.comp_sub, <- Category.assoc, he, ha, sub_self]
    refine (left.desc' _ zero).elim fun w hw => Exists.intro w ?_
    change CategoryStruct.comp p w = b - CategoryStruct.comp e k at hw
    apply (cancel_epi p).mp
    rw [<- Category.assoc, hw, Preadditive.sub_comp, ht, Category.assoc, kq, comp_zero,
      sub_zero]
  next =>
    intro h
    refine h.elim fun w hw => ?_
    have zero : CategoryStruct.comp (b - CategoryStruct.comp p w) q = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, hw, ht, sub_self]
    refine (right.lift' _ zero).elim fun e he => Exists.intro e ?_
    change CategoryStruct.comp e k = b - CategoryStruct.comp p w at he
    apply (cancel_mono k).mp
    rw [Category.assoc, he, Preadditive.comp_sub, <- Category.assoc, dp, zero_comp,
      sub_zero, ha]

include left right in
/-- Testing only the relations given by j suffices. If every admissible
map to the lower kernel extends, pulling back along p cannot make a
nonliftable map liftable. -/
theorem lift_comp_epi_iff_of_extend {J : C} (j : Quiver.Hom J A)
    (jd : CategoryStruct.comp j d = 0)
    (extend : forall a : Quiver.Hom A K, CategoryStruct.comp j a = 0 ->
      exists e : Quiver.Hom E K, CategoryStruct.comp d e = a)
    (t : Quiver.Hom F Z) :
    (exists b : Quiver.Hom E W, CategoryStruct.comp b q = CategoryStruct.comp p t) <->
      exists w : Quiver.Hom F W, CategoryStruct.comp w q = t := by
  constructor
  next =>
    intro h
    refine h.elim fun b hb => ?_
    have zero : CategoryStruct.comp (CategoryStruct.comp d b) q = 0 := by
      rw [Category.assoc, hb, <- Category.assoc, dp, zero_comp]
    refine (right.lift' _ zero).elim fun a ha => ?_
    change CategoryStruct.comp a k = CategoryStruct.comp d b at ha
    apply (extend_iff_lift_quotient left right a b t ha hb).mp
    apply extend
    apply (cancel_mono k).mp
    rw [Category.assoc, ha, <- Category.assoc, jd, zero_comp, zero_comp]
  next =>
    intro h
    refine h.elim fun w hw => Exists.intro (CategoryStruct.comp p w) ?_
    rw [Category.assoc, hw]

end CategoryTheory.ShortComplex
