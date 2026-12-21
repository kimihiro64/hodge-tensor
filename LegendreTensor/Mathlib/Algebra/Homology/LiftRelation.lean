/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Homology.PresentationExt

/-!
# Recovering extensions from a relation in degree two

Take short exact sequences B -> D -> J, P -> F -> I, and I -> O -> Z.
Dimension shift through the first sequence. A single relation in O
then detects whether the degree-two class in F comes from P. Its
evaluation against sections of J is the composite of two boundary
maps when the class is a product of extensions.
-/

open CategoryTheory CategoryTheory.Abelian

set_option autoImplicit false
noncomputable section
universe w v u
namespace CategoryTheory.Abelian.Ext
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {B D J P F I O Z : C}
  {k : Quiver.Hom B D} {l : Quiver.Hom D J} {kl : CategoryStruct.comp k l = 0}
  {i : Quiver.Hom P F} {p : Quiver.Hom F I} {ip : CategoryStruct.comp i p = 0}
  {j : Quiver.Hom I O} {q : Quiver.Hom O Z} {jq : CategoryStruct.comp j q = 0}
  (h : (ShortComplex.mk k l kl).ShortExact)
  (g : (ShortComplex.mk i p ip).ShortExact)
  (r : (ShortComplex.mk j q jq).ShortExact)

private theorem post_shift (x : Ext.{w} J B 1) (y : Ext.{w} B F 1)
    (v : Ext.{w} F I 0) :
    (x.comp y (show 1 + 1 = 2 from rfl)).comp v (add_zero 2) =
      x.comp (y.comp v (add_zero 1)) (show 1 + 1 = 2 from rfl) := by
  rw [comp_assoc_of_third_deg_zero]

private theorem shift_push (x : Ext.{w} J B 1) (f : Quiver.Hom F I)
    (y : Ext.{w} B F 1) :
    pushAlong 2 J f (x.comp y (show 1 + 1 = 2 from rfl)) =
      x.comp (pushAlong 1 B f y) (show 1 + 1 = 2 from rfl) :=
  post_shift x y _

include r in
private theorem through_mono (bz : Subsingleton (Ext.{w} B Z 0))
    (a : Ext.{w} B I 1) (ha : pushAlong 1 B j a = 0) : a = 0 := by
  have e := (covariantSequence_exact B r 0 1 rfl).exact 2
  rw [ShortComplex.ab_exact_iff] at e
  refine (e a ha).elim fun b hb => ?_
  rw [<- hb, bz.elim b 0]
  exact map_zero (r.extClass.postcomp B (zero_add 1))

include h in
private theorem through_shift (d : Subsingleton (Ext.{w} D O 1))
    (a : Ext.{w} B O 1)
    (ha : h.extClass.comp a (show 1 + 1 = 2 from rfl) = 0) : a = 0 := by
  have e := (contravariantSequence_exact h O 1 2 rfl).exact 1
  rw [ShortComplex.ab_exact_iff] at e
  refine (e a ha).elim fun b hb => ?_
  rw [<- hb, d.elim b 0]
  exact map_zero (pullAlong 1 k O)

private theorem zero_eval {L M N : AddCommGrpCat.{w}} (f : Quiver.Hom L M)
    (g : Quiver.Hom M N) (h0 : 0 = CategoryStruct.comp f g) (a : L) :
    g.hom (f.hom a) = 0 := by
  change (CategoryStruct.comp f g).hom a = 0
  rw [<- h0]
  rfl

private theorem push_twice (ip : CategoryStruct.comp i p = 0) (a : Ext.{w} B P 1) :
    pushAlong 1 B p (pushAlong 1 B i a) = 0 := by
  have e := (extFunctorObj.{w} B 1).map_comp i p
  rw [ip, Functor.map_zero] at e
  exact zero_eval _ _ e a

include h g r in
/-- A degree-two relation after the inclusion into O tests for a
degree-one lift to P. No vanishing in degree two with target O is
needed. -/
theorem lift_relation_iff (df : Subsingleton (Ext.{w} D F 1))
    (df' : Subsingleton (Ext.{w} D F 2)) (d : Subsingleton (Ext.{w} D O 1))
    (bz : Subsingleton (Ext.{w} B Z 0)) (x : Ext.{w} J F 2) :
    pushAlong 2 J j (pushAlong 2 J p x) = 0 <->
      exists a : Ext.{w} B P 1,
        h.extClass.comp (pushAlong 1 B i a) (show 1 + 1 = 2 from rfl) = x := by
  constructor
  next =>
    intro rel
    refine ((presentation_shift_bijective h (show 1 + 1 = 2 from rfl) df df').2 x).elim
      fun b hb => ?_
    change h.extClass.comp b (show 1 + 1 = 2 from rfl) = x at hb
    rw [<- hb, shift_push, shift_push] at rel
    have vanish := through_mono r bz _ (through_shift h d _ rel)
    have e := (covariantSequence_exact B g 1 2 rfl).exact 0
    rw [ShortComplex.ab_exact_iff] at e
    refine (e b vanish).elim fun a ha => Exists.intro a ?_
    change pushAlong 1 B i a = b at ha
    rw [ha, hb]
  next =>
    intro t
    refine t.elim fun a ha => ?_
    rw [<- ha, shift_push, push_twice (ip := ip), comp_zero, map_zero]

variable {V X : C} {u : Quiver.Hom F V} {v : Quiver.Hom V B}
  {uv : CategoryStruct.comp u v = 0} (t : (ShortComplex.mk u v uv).ShortExact)

include h t in
/-- Evaluating the product of extensions gives every degree-two value
when the two intermediate obstruction groups vanish. -/
theorem product_evaluation_surjective (xd : Subsingleton (Ext.{w} X D 1))
    (xv : Subsingleton (Ext.{w} X V 2)) :
    Function.Surjective ((h.extClass.comp t.extClass (show 1 + 1 = 2 from rfl)).postcomp
      X (zero_add 2)) := by
  intro a
  have e := (covariantSequence_exact X t 1 2 rfl).exact 2
  have d := (covariantSequence_exact X h 0 1 rfl).exact 2
  rw [ShortComplex.ab_exact_iff] at e d
  refine (e a (xv.elim _ _)).elim fun b hb => ?_
  refine (d b (xd.elim _ _)).elim fun c hc => Exists.intro c ?_
  change b.comp t.extClass (show 1 + 1 = 2 from rfl) = a at hb
  change c.comp h.extClass (zero_add 1) = b at hc
  rw [<- hc] at hb
  exact (comp_assoc c h.extClass t.extClass rfl rfl rfl).symm.trans hb

end CategoryTheory.Abelian.Ext
