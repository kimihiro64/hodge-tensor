/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepWords

/-!
# Regroup the retained contraction by counts at each center

The positions at different centers may have different cardinalities.
Centers have their own indices even if their spatial images coincide.
The local sum over orders takes place inside the signed contraction.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Sweep

universe u v w

variable {I C : Type} {S T : Type u} {J : C -> Type}

/-- The local orders of a specified profile. -/
def orders (I : Type) [Fintype I] [DecidableEq I] (p : Fin 3 -> Nat) :
    Finset (I -> Fin 3) :=
  Finset.univ.filter (fun w => tally w = p)

variable [Fintype C] [DecidableEq C] [forall o, Fintype (J o)]
    [forall o, DecidableEq (J o)]

/-- Counts at every center, before aggregating. -/
def profile (w : (o : C) -> J o -> Fin 3) (o : C) : Fin 3 -> Nat :=
  tally (w o)

/-- Exactly the profiles realized by some assignment. -/
def profiles (J : C -> Type) [forall o, Fintype (J o)] [forall o, DecidableEq (J o)] :
    Finset (C -> Fin 3 -> Nat) := Finset.univ.image (profile (J := J))

/-- Total multiplicity of each symbol. -/
def total (p : C -> Fin 3 -> Nat) (j : Fin 3) : Nat := Finset.univ.sum fun o => p o j

/-- A layout is a partition with a specified enumeration of positions. -/
def arrange (e : Equiv (Sigma J) I) :
    Equiv ((o : C) -> J o -> Fin 3) (I -> Fin 3) :=
  (Equiv.piCurry (fun o (_ : J o) => Fin 3)).symm.trans
    (Equiv.arrowCongr e (Equiv.refl _))

omit [Fintype C] [DecidableEq C] [forall o, Fintype (J o)]
    [forall o, DecidableEq (J o)] in
theorem arrange_apply (e : Equiv (Sigma J) I) (w : (o : C) -> J o -> Fin 3)
    (o : C) (j : J o) : arrange e w (e (Sigma.mk o j)) = w o j := by
  change w (e.symm (e (Sigma.mk o j))).1 (e.symm (e (Sigma.mk o j))).2 = _
  rw [e.symm_apply_apply]

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] [DecidableEq C] [forall o, DecidableEq (J o)] in
theorem tally_arrange (e : Equiv (Sigma J) I) (w : (o : C) -> J o -> Fin 3) :
    tally (arrange e w) = total (profile w) := by
  funext k
  have h := e.sum_comp (fun i => if arrange e w i = k then 1 else (0 : Nat))
  rw [Fintype.sum_sigma] at h
  simpa [arrange_apply, Finset.sum_boole, tally, total, profile] using h.symm

/-- One selector per center ranges over precisely the words in the fiber. -/
theorem profile_orders (J : C -> Type) [forall o, Fintype (J o)]
    [forall o, DecidableEq (J o)] (p : C -> Fin 3 -> Nat) :
    Finset.univ.filter (fun w => profile (J := J) w = p) =
      Fintype.piFinset (fun o => orders (J o) (p o)) := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, orders]
  exact funext_iff

variable [Fintype S]

/-- The original signed coefficient remains outside every local sum. -/
def Table.group (F : Table I S T) (e : Equiv (Sigma J) I)
    (p : C -> Fin 3 -> Nat) (t : T) : Real :=
  Finset.univ.sum fun s => (F.coeff t s : Real) * Finset.univ.prod fun o =>
    (orders (J o) (p o)).sum fun w =>
      Finset.univ.prod fun j => F.entry t s (e (Sigma.mk o j)) (w j)

omit [DecidableEq I] in
theorem Table.profile_sum (F : Table I S T) (e : Equiv (Sigma J) I)
    (p : C -> Fin 3 -> Nat) (t : T) :
    ((Finset.univ.filter (fun w => profile (J := J) w = p)).sum
      fun w => F.value t (arrange e w)) = F.group e p t := by
  rw [profile_orders]
  unfold Table.value evaluate Table.group
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [<- Finset.mul_sum, Finset.prod_univ_sum]
  apply congrArg (fun v => (F.coeff t s : Real) * v)
  apply Finset.sum_congr rfl
  intro w _
  rw [<- e.prod_comp (fun i => F.entry t s i (arrange e w i)), Fintype.prod_sigma]
  simp only [arrange_apply]

open Classical in
/-- The exact sum of the retained profiles, with the two original
cutoffs. No independence between the signed summands is assumed. -/
theorem Table.kept_centers (F : Table I S T) (e : Equiv (Sigma J) I)
    (l u : Real) (t : T) :
    F.kept l u t = (profiles J).sum fun p =>
      if allowed (Fintype.card I) l u (total p) then F.group e p t else 0 := by
  rw [F.kept_words, <- (arrange e).sum_comp]
  have h : forall w, Membership.mem Finset.univ w ->
      Membership.mem (profiles J) (profile (J := J) w) :=
    fun w hw => Finset.mem_image_of_mem _ hw
  rw [<- Finset.sum_fiberwise_of_maps_to h]
  apply Finset.sum_congr rfl
  intro p _
  rw [<- F.profile_sum]
  by_cases good : allowed (Fintype.card I) l u (total p)
  next =>
    rw [ite_eq_left good]
    apply Finset.sum_congr rfl
    intro w hw
    rw [tally_arrange, (Finset.mem_filter.mp hw).2, ite_eq_left good]
  next =>
    rw [ite_eq_right good]
    apply Finset.sum_eq_zero
    intro w hw
    rw [tally_arrange, (Finset.mem_filter.mp hw).2, ite_eq_right good]

end TensorGeometry.Sweep

end
