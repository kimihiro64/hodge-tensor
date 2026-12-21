/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CycleObserver

/-!
# A signed slot from a failure of rational cycle generation

The Hodge classes and the cycle span are subspaces of the same
cohomology group. Their intersection suffices here. A separating
functional gives two maps on a scalar line plus the dual of the
Hodge space. The second map evaluates an actual Hodge class.

The final theorem uses the generators of the upstream cycle span
through CycleObserver. The geometric action on powers is open.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace LegendreTensor.Hodge
noncomputable section
variable {V : Type} [AddCommGroup V] [Module Rat V] {I : Type}
    (H : Submodule Rat V) (U : I -> Prop) (c : forall i, U i -> V)

variable (C : Submodule Rat V)

/-- A scalar slot and the rational dual of the actual Hodge space. -/
abbrev CycleSlot := Prod Rat (Module.Dual Rat H)

/-- The sign on the scalar slot. -/
def slotSign : Module.End Rat (CycleSlot H) :=
  (-LinearMap.fst Rat Rat _).prod (LinearMap.snd Rat Rat _)

/-- Insertion of the restricted observer. -/
def slotInsert (u : Module.Dual Rat H) :
    Module.End Rat (CycleSlot H) :=
  (0 : Module.Dual Rat (CycleSlot H)).prod ((LinearMap.fst Rat Rat _).smulRight u)

/-- Removal by evaluation on a rational Hodge class. -/
def slotRemove (h : H) : Module.End Rat (CycleSlot H) :=
  ((Module.Dual.eval Rat H h).comp (LinearMap.snd Rat Rat (Module.Dual Rat H))).prod 0

/-- The subspace of functionals invisible on the specified classes. -/
def slotSilent (T : Submodule Rat H) : Submodule Rat (CycleSlot H) :=
  T.dualAnnihilator.comap (LinearMap.snd Rat Rat _)

/-- The subspace cut out by actual cycle membership in this degree. -/
def visibleClasses : Submodule Rat H :=
  C.comap H.subtype

/-- Normalization on a Hodge class, with either stability of the
annihilator or vanishing of the reverse operation on it. -/
def signedSlot (T : Submodule Rat H) : Prop :=
  Exists fun u : Module.Dual Rat H =>
  Exists fun h : H =>
    let D := slotInsert H u
    let Q := slotRemove H h
    let S := slotSign H
    u h = 1 /\
    (forall z, Membership.mem (slotSilent H (visibleClasses H C)) (D z)) /\
    ((forall z, Membership.mem (slotSilent H T) (D z)) \/
      (forall z : slotSilent H T, Q z = 0)) /\
    D * D = 0 /\ Q * Q = 0 /\ S * S = 1 /\
    S * D = -(D * S) /\ S * Q = -(Q * S) /\
    forall z : CycleSlot H, (D * Q + Q * D) z = (z.1, HSMul.hSMul (z.2 h) u)

/-- Choose the class inside T whenever the observer sees T. -/
theorem build_signedSlot (T : Submodule Rat H)
    (u : Module.Dual Rat H)
    (kill : visibleClasses H C <= LinearMap.ker u)
    (a : H) (ha : Not (u a = 0)) : signedSlot H C T := by
  have select : Exists fun h : H =>
      u h = 1 /\ (T <= LinearMap.ker u \/ Membership.mem T h) := by
    have scale (x : H) (hx : Not (u x = 0)) :
        u (HSMul.hSMul (Inv.inv (u x)) x) = 1 := by
      rw [map_smul, smul_eq_mul]
      exact (isUnit_iff_ne_zero.mpr hx).inv_mul_cancel
    by_cases ht : T <= LinearMap.ker u
    next => exact Exists.intro _ (And.intro (scale a ha) (Or.inl ht))
    next =>
      by_contra no
      apply ht
      intro x hx
      by_contra bad
      exact no (Exists.intro _ (And.intro (scale x bad) (Or.inr (T.smul_mem _ hx))))
  refine Exists.elim select (fun h hh => ?_)
  refine Exists.intro u (Exists.intro h ?_)
  dsimp only
  refine And.intro hh.1 (And.intro ?_ (And.intro ?_ ?_))
  next =>
    intro z
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    change HSMul.hSMul z.1 (u x) = 0
    rw [LinearMap.mem_ker.mp (kill hx), smul_zero]
  next =>
    cases hh.2 with
    | inl ht =>
      left
      intro z
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro x hx
      change HSMul.hSMul z.1 (u x) = 0
      rw [LinearMap.mem_ker.mp (ht hx), smul_zero]
    | inr ht =>
      right
      intro z
      change (z.val.2 h, (0 : Module.Dual Rat H)) = 0
      have he : z.val.2 h = 0 := (Submodule.mem_dualAnnihilator _).mp z.property h ht
      rw [he]
      rfl
  next =>
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
    next =>
      apply LinearMap.ext
      intro z
      change ((0 : Rat), HSMul.hSMul (0 : Rat) u) = (0, 0)
      rw [zero_smul]
    next =>
      apply LinearMap.ext
      intro z
      change ((0 : Module.Dual Rat H) h, (0 : Module.Dual Rat H)) = (0, 0)
      rfl
    next =>
      apply LinearMap.ext
      intro z
      change (- -z.1, z.2) = z
      rw [neg_neg]
    next =>
      apply LinearMap.ext
      intro z
      change (-(0 : Rat), HSMul.hSMul z.1 u) =
        (-(0 : Rat), -HSMul.hSMul (-z.1) u)
      rw [neg_smul, neg_neg]
    next =>
      apply LinearMap.ext
      intro z
      change (-(z.2 h), (0 : Module.Dual Rat H)) = (-(z.2 h), -(0 : Module.Dual Rat H))
      rw [neg_zero]
    next =>
      intro z
      change ((0 : Rat) + HSMul.hSMul z.1 (u h),
        HSMul.hSMul (z.2 h) u + (0 : Module.Dual Rat H)) = _
      rw [hh.1, smul_eq_mul, mul_one, zero_add, add_zero]

/-- No auxiliary duality or finiteness hypothesis. Each choice of
test classes gives the same criterion for the full cycle inclusion. -/
theorem cycle_iff_no_signedSlot (T : Submodule Rat H) :
    H <= C <-> Not (signedSlot H C T) := by
  constructor
  next =>
    intro cover witness
    refine Exists.elim witness (fun u hu => ?_)
    refine Exists.elim hu (fun h hh => ?_)
    have mem : Membership.mem (visibleClasses H C) h := cover h.property
    have hz := hh.2.1 (1, 0)
    have van : HSMul.hSMul (1 : Rat) (u h) = 0 :=
      (Submodule.mem_dualAnnihilator _).mp hz h mem
    rw [one_smul, hh.1] at van
    exact one_ne_zero van
  next =>
    intro exclude x hx
    by_contra outside
    refine Exists.elim (Submodule.exists_le_ker_of_notMem outside) (fun f hf => ?_)
    apply exclude
    refine build_signedSlot H C T (f.domRestrict H) ?_
      (Subtype.mk x hx) hf.1
    exact fun a ha => hf.2 (show Membership.mem C a.val from ha)

/-- Exclude the witnesses for every test subspace of this Hodge space. -/
def noSignedSlot : Prop := forall T : Submodule Rat H, Not (signedSlot H C T)

/-- The observer condition is precisely the absence of signed witnesses. -/
theorem annihilation_iff_noSignedSlot :
    annihilation H U c <->
      noSignedSlot H (sSup {Submodule.span Rat {c i h} | (i : I) (h : U i)}) := by
  rw [<- annihilation_iff]
  constructor
  next => exact fun cover T => (cycle_iff_no_signedSlot _ _ T).mp cover
  next =>
    intro exclude
    exact (cycle_iff_no_signedSlot _ _ Bot.bot).mpr (exclude Bot.bot)

/-- Use the individual components to specify the cycle span. -/
def noComponentSlot : Prop :=
  noSignedSlot H (sSup {Submodule.span Rat {c i h} | (i : I) (h : U i)})

/-- Full signed slot criterion for the upstream proposition. -/
theorem hodge_iff_no_signedSlot :
    HodgeConjecture <->
      forall (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
        (q : Nat), noComponentSlot (hodgeClasses Rat X q)
          (fun z : X.left => Order.coheight z = q)
          (fun z hz => cycleComponentSheafClass X z hz) := by
  apply hodge_iff_no_observer.trans
  refine forall_congr' (fun X => ?_)
  refine forall_congr' (fun _ => ?_)
  refine forall_congr' (fun _ => ?_)
  refine forall_congr' (fun _ => ?_)
  refine forall_congr' (fun q => ?_)
  exact annihilation_iff_noSignedSlot _ _ _

end
end LegendreTensor.Hodge
