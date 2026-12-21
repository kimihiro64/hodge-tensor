/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Homology.PresentationExt

/-!
# Restriction of maps between extensions

A morphism of middle terms can be tested on the subobject if maps
out of the quotient vanish. A nonsplit source excludes nonzero
restrictions which would act injectively on the extension class.
-/

open CategoryTheory CategoryTheory.Abelian

set_option autoImplicit false
noncomputable section
universe w v u
namespace CategoryTheory.Abelian.Ext
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {A T D : C} {i : Quiver.Hom A T} {p : Quiver.Hom T D}
  {z : CategoryStruct.comp i p = 0} (hs : (ShortComplex.mk i p z).ShortExact)

variable {J M K : C} {j : Quiver.Hom J M} {q : Quiver.Hom M K}
  {zz : CategoryStruct.comp j q = 0} (ht : (ShortComplex.mk j q zz).ShortExact)

include ht in
private theorem middle_vanish (dj : Subsingleton (Ext.{w} D J 0))
    (dk : Subsingleton (Ext.{w} D K 0)) : Subsingleton (Ext.{w} D M 0) := by
  have triv (a : Ext D M 0) : a = 0 := by
    have e := (covariantSequence_exact D ht 0 1 rfl).exact 0
    rw [ShortComplex.ab_exact_iff] at e
    refine (e a (dk.elim _ _)).elim fun b hb => ?_
    rw [<- hb, dj.elim b 0]
    exact map_zero (pushAlong 0 D j)
  exact Subsingleton.intro fun x y => (triv x).trans (triv y).symm

include ht in
private theorem push_detects (dk : Subsingleton (Ext.{w} D K 0))
    (a : Ext.{w} D J 1) (ha : pushAlong 1 D j a = 0) : a = 0 := by
  have e := (covariantSequence_exact D ht 0 1 rfl).exact 2
  rw [ShortComplex.ab_exact_iff] at e
  refine (e a ha).elim fun b hb => ?_
  rw [<- hb, dk.elim b 0]
  exact map_zero (ht.extClass.postcomp D (zero_add 1))

private theorem push_zero (x : Ext.{w} D A 1) (b : Ext.{w} A J 0)
    (f : Ext.{w} J M 0) (h : x.comp (b.comp f rfl) (add_zero 1) = 0) :
    (x.comp b (add_zero 1)).comp f (add_zero 1) = 0 := by
  rw [comp_assoc_of_third_deg_zero, h]

private theorem restrict_zero {x : Ext.{w} D A 1} {f : Ext.{w} A T 0}
    (h : x.comp f (add_zero 1) = 0) (a : Ext.{w} T M 0) :
    x.comp (f.comp a (add_zero 0)) (add_zero 1) = 0 := by
  rw [<- comp_assoc_of_second_deg_zero, h, zero_comp]

include hs ht in
/-- When the target quotient receives no maps from either end of the
source, and the source quotient has no maps into the target subobject,
a nonzero map forces a nonzero restriction killing the extension. -/
theorem extension_map_vanish
    (ak : Subsingleton (Ext.{w} A K 0)) (dk : Subsingleton (Ext.{w} D K 0))
    (dj : Subsingleton (Ext.{w} D J 0))
    (test : forall b : Ext.{w} A J 0, hs.extClass.comp b (add_zero 1) = 0 -> b = 0) :
    Subsingleton (Ext.{w} T M 0) := by
  have triv (a : Ext T M 0) : a = 0 := by
    have e := (covariantSequence_exact A ht 0 1 rfl).exact 0
    rw [ShortComplex.ab_exact_iff] at e
    refine (e (pullAlong 0 i M a) (ak.elim _ _)).elim fun b hb => ?_
    change pushAlong 0 A j b = pullAlong 0 i M a at hb
    have kill : hs.extClass.comp (pullAlong 0 i M a) (add_zero 1) = 0 := by
      exact restrict_zero hs.extClass_comp a
    rw [<- hb] at kill
    have ez : pushAlong 1 D j (hs.extClass.comp b (add_zero 1)) = 0 := by
      exact push_zero hs.extClass b _ kill
    have bz := test b (push_detects ht dk _ ez)
    rw [bz, map_zero] at hb
    have c := (contravariantSequence_exact hs M 0 1 rfl).exact 0
    rw [ShortComplex.ab_exact_iff] at c
    refine (c a hb.symm).elim fun v hv => ?_
    rw [<- hv, (middle_vanish ht dj dk).elim v 0]
    exact map_zero (pullAlong 0 p M)
  exact Subsingleton.intro fun x y => (triv x).trans (triv y).symm

include hs in
/-- Lift a restriction and then apply a surjective map. Only the obstruction
group in degree two for the kernel of restriction needs to vanish. -/
theorem extension_section_surjective {V : Type*}
    (zero : Subsingleton (Ext.{w} D M 2))
    (sym : Ext.{w} A M 1 -> V) (onto : Function.Surjective sym) :
    Function.Surjective (fun x : Ext.{w} T M 1 => sym (pullAlong 1 i M x)) := by
  intro v
  refine (onto v).elim fun a ha => ?_
  have e := (contravariantSequence_exact hs M 1 2 rfl).exact 1
  rw [ShortComplex.ab_exact_iff] at e
  refine (e a (zero.elim _ _)).elim fun x hx => Exists.intro x ?_
  exact (congrArg sym hx).trans ha

end CategoryTheory.Abelian.Ext
