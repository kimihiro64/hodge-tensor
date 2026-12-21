/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Common lifts before observation

Two linear maps must give the same value before a further linear
observation. The admissible dimension is determined by three ranks
and the kernel on the common image.
-/

set_option autoImplicit false
noncomputable section
namespace LinearMap
open Module

variable {K E F V W T : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup T] [Module K T]

private theorem lift_range_value (f : LinearMap (RingHom.id K) E V)
    (u : LinearMap (RingHom.id K) T V) (h : forall t, Membership.mem f.range (u t)) :
    exists x : LinearMap (RingHom.id K) T E, f.comp x = u := by
  refine (f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict).elim
    fun r hr => ?_
  refine Exists.intro (r.comp (u.codRestrict f.range h)) ?_
  apply LinearMap.ext
  intro t
  exact congrArg Subtype.val (LinearMap.congr_fun hr (u.codRestrict f.range h t))

variable (f : LinearMap (RingHom.id K) E V) (g : LinearMap (RingHom.id K) F V)
    (b : LinearMap (RingHom.id K) V W)

/-- Exact rank test for two linear lifts agreeing before observation
and retaining all information after observation. -/
theorem exists_joint_lift_iff (T : Type*) [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] [FiniteDimensional K E] [FiniteDimensional K F] :
    (exists x : LinearMap (RingHom.id K) T E, exists y : LinearMap (RingHom.id K) T F,
      f.comp x = g.comp y /\ Function.Injective (b.comp (f.comp x))) <->
    finrank K (f.coprod g).range + finrank K T +
      finrank K (b.domRestrict (min f.range g.range)).ker <=
        finrank K f.range + finrank K g.range := by
  let I := min f.range g.range
  let m := b.domRestrict I
  have dim : finrank K (f.coprod g).range + finrank K m.range + finrank K m.ker =
      finrank K f.range + finrank K g.range := by
    rw [add_assoc, m.finrank_range_add_finrank_ker, range_coprod]
    exact Submodule.finrank_sup_add_finrank_inf_eq f.range g.range
  rw [<- dim, Nat.add_le_add_iff_right, Nat.add_le_add_iff_left]
  constructor
  next =>
    intro lifts
    refine lifts.elim fun x hx => hx.elim fun y hy => ?_
    have sub : (b.comp (f.comp x)).range <= m.range := by
      intro w hw
      refine (mem_range.mp hw).elim fun t ht => ?_
      have both : Membership.mem I (f.comp x t) := by
        apply Submodule.mem_inf.mpr
        refine And.intro (mem_range.mpr (Exists.intro (x t) rfl)) ?_
        rw [hy.1]
        exact mem_range.mpr (Exists.intro (y t) rfl)
      exact mem_range.mpr (Exists.intro (Subtype.mk _ both) ht)
    rw [<- finrank_range_of_inj hy.2]
    exact Submodule.finrank_mono sub
  next =>
    intro size
    refine (finrank_le_iff_exists_linearMap.mp size).elim fun z hz => ?_
    refine (lift_range_value m (m.range.subtype.comp z)
      (fun t => (z t).property)).elim fun u hu => ?_
    let v := I.subtype.comp u
    refine (lift_range_value f v (fun t => (Submodule.mem_inf.mp (u t).property).1)).elim
      fun x hx => ?_
    refine (lift_range_value g v (fun t => (Submodule.mem_inf.mp (u t).property).2)).elim
      fun y hy => ?_
    refine Exists.intro x (Exists.intro y (And.intro (hx.trans hy.symm) ?_))
    rw [hx]
    change Function.Injective (m.comp u)
    rw [hu]
    exact m.range.subtype_injective.comp hz

/-- Independent observations of common values need independent
parameters on both sides, including when the observation has a kernel. -/
theorem joint_lift_cost [FiniteDimensional K E] [FiniteDimensional K F]
    (x : LinearMap (RingHom.id K) T E) (y : LinearMap (RingHom.id K) T F)
    (same : f.comp x = g.comp y) (detected : Function.Injective (b.comp (f.comp x))) :
    2 * finrank K T <= finrank K E + finrank K F := by
  have hx : Function.Injective x := by
    intro s t h
    apply detected
    simp only [comp_apply, h]
  have hy : Function.Injective y := by
    rw [same] at detected
    intro s t h
    apply detected
    simp only [comp_apply, h]
  rw [two_mul]
  exact Nat.add_le_add (finrank_le_finrank_of_injective hx)
    (finrank_le_finrank_of_injective hy)

end LinearMap
