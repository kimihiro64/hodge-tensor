/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Rat
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Rational projections preserving a chosen integer lattice

The image of the lattice in a rational quotient is torsion free.
Splitting onto this image over the integers avoids exceptional primes.
-/

set_option autoImplicit false

noncomputable section

variable {V I : Type*} [AddCommGroup V] [Module Rat V]

/-- Clear coordinates in a rational basis without choosing a denominator
for the whole space. -/
theorem Module.Basis.exists_pos_zspan (b : Module.Basis I Rat V) (x : V) :
    Exists fun n : Nat => 0 < n /\
      Membership.mem (Submodule.span Int (Set.range b)) (HSMul.hSMul (n:Rat) x) := by
  let L := Submodule.span Int (Set.range b)
  have h : Membership.mem (Submodule.span Rat (Set.range b)) x := b.mem_span x
  induction h using Submodule.span_induction with
  | mem y hy =>
    refine Exists.intro 1 (And.intro (by decide) ?_)
    rw [Nat.cast_one, one_smul]
    exact Submodule.subset_span hy
  | zero =>
    refine Exists.intro 1 (And.intro (by decide) ?_)
    rw [smul_zero]
    exact L.zero_mem
  | add x y _ _ hx hy =>
    refine Exists.elim hx (fun r hr => Exists.elim hy (fun s hs => ?_))
    refine Exists.intro (r*s) (And.intro (Nat.mul_pos hr.1 hs.1) ?_)
    rw [Nat.cast_mul, smul_add]
    apply L.add_mem
    next =>
      rw [mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]
      exact L.nsmul_mem hr.2 s
    next =>
      rw [mul_smul, Nat.cast_smul_eq_nsmul]
      exact L.nsmul_mem hs.2 r
  | smul a x _ hx =>
    refine Exists.elim hx (fun n hn => ?_)
    refine Exists.intro (n * a.den) (And.intro (Nat.mul_pos hn.1 a.den_pos) ?_)
    rw [Nat.cast_mul, smul_smul, mul_assoc, Rat.den_mul_eq_num, mul_comm,
      mul_smul, Int.cast_smul_eq_zsmul]
    exact L.smul_mem a.num hn.2

/-- Every rational subspace has a retraction preserving the integer
span of an arbitrary finite rational basis. -/
theorem Submodule.exists_projection_preserving_zspan [Finite I]
    (P : Submodule Rat V) (b : Module.Basis I Rat V) :
    Exists fun e : Module.End Rat V =>
      (forall x, Membership.mem P (e x)) /\
      (forall x, Membership.mem P x -> e x = x) /\
      forall x, Membership.mem (Submodule.span Int (Set.range b)) x ->
        Membership.mem (Submodule.span Int (Set.range b)) (e x) := by
  let L := Submodule.span Int (Set.range b)
  let f := (P.mkQ.restrictScalars Int).comp L.subtype
  have fin : Module.Finite Int L := Module.Finite.span_of_finite Int (Set.finite_range b)
  have rangeFin : Module.Finite Int (LinearMap.range f) := Module.Finite.range f
  have tf : Module.IsTorsionFree Int (LinearMap.range f) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro z x hx
    by_cases h : z = 0
    next => exact Or.inl h
    have eq : HSMul.hSMul z x.val = 0 := congrArg Subtype.val hx
    rw [<- Int.cast_smul_eq_zsmul Rat] at eq
    exact Or.inr (Subtype.ext ((smul_eq_zero.mp eq).resolve_left (Int.cast_ne_zero.mpr h)))
  have free : Module.Free Int (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  refine Exists.elim (f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict f)) (fun g hg => ?_)
  let r : Module.End Int L := LinearMap.id - g.comp f.rangeRestrict
  have lands (x : L) : Membership.mem P (r x).val := by
    have eq : f.rangeRestrict (g (f.rangeRestrict x)) = f.rangeRestrict x :=
      DFunLike.congr_fun hg _
    have van : f (r x) = 0 := by
      change f (x - g (f.rangeRestrict x)) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val eq.symm
    exact (Submodule.Quotient.mk_eq_zero P).mp van
  have fixes (x : L) (hx : Membership.mem P x.val) : r x = x := by
    have zero : f.rangeRestrict x = 0 :=
      Subtype.ext ((Submodule.Quotient.mk_eq_zero P).mpr hx)
    change x - g (f.rangeRestrict x) = x
    rw [zero, map_zero, sub_zero]
  let B := b.restrictScalars Int
  let e := b.constr Rat (fun i => (r (B i)).val)
  have agree : (e.restrictScalars Int).comp L.subtype = L.subtype.comp r := by
    apply B.ext
    intro i
    change e (B i).val = (r (B i)).val
    have eq : (B i).val = b i := b.restrictScalars_apply Int i
    rw [eq]
    exact b.constr_basis Rat (fun j => (r (B j)).val) i
  have onL (x : L) : e x.val = (r x).val := DFunLike.congr_fun agree x
  refine Exists.intro e (And.intro ?_ (And.intro ?_ ?_))
  next =>
    intro x
    refine Exists.elim (b.exists_pos_zspan x) (fun n hn => ?_)
    let y : L := Subtype.mk (HSMul.hSMul (n:Rat) x) hn.2
    have mem : Membership.mem P (e (HSMul.hSMul (n:Rat) x)) := by
      change Membership.mem P (e y.val)
      rw [onL]
      exact lands y
    rw [map_smul] at mem
    have ne : Not ((n:Rat) = 0) := Nat.cast_ne_zero.mpr hn.1.ne'
    have result := P.smul_mem (Inv.inv (n:Rat)) mem
    rw [smul_smul] at result
    simpa [ne] using result
  next =>
    intro x hx
    refine Exists.elim (b.exists_pos_zspan x) (fun n hn => ?_)
    let y : L := Subtype.mk (HSMul.hSMul (n:Rat) x) hn.2
    have ne : Not ((n:Rat) = 0) := Nat.cast_ne_zero.mpr hn.1.ne'
    apply smul_right_injective V ne
    change HSMul.hSMul (n:Rat) (e x) = HSMul.hSMul (n:Rat) x
    rw [<- map_smul]
    exact (onL y).trans (congrArg Subtype.val (fixes y (P.smul_mem (n:Rat) hx)))
  next =>
    intro x hx
    let y : L := Subtype.mk x hx
    change Membership.mem L (e y.val)
    rw [onL]
    exact (r y).property

end
