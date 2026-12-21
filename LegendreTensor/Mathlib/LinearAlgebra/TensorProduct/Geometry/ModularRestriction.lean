/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ModularDyadic
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Restriction

/-!
# Restrictions of direct copies with controlled height

A map on disjoint blocks is the same array of coefficients as a
family of local maps indexed by a common copy label. This identification
keeps the height exactly. Substitution multiplies the copy counts and
requires summing over just one intermediate alphabet at each site.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Modular

open Sweep

universe u v w

variable {A : Type u} {X Y Z : A -> Type v}
    {J K : Type v} {h b a : Nat}

/-- Entrywise height in the specified bases, at every site. -/
def Bounded (h : Nat) (f : LocalMap Real X Y) : Prop :=
  forall i y x, Height h (f i y x)

/-- Input alphabet for a direct sum of labeled copies. -/
abbrev Copies (J : Type v) (X : A -> Type v) (i : A) :=
  Sigma (fun _ : J => X i)

/-- Split the columns of a map on the direct copies. -/
def splitMap (g : LocalMap Real (Copies J X) Y) (j : J) : LocalMap Real X Y :=
  fun i y x => g i y (Sigma.mk j x)

variable [Fintype A] [Fintype J] [forall i, Fintype (X i)]

/-- The direct copies of a tensor use the same label on every leg. -/
def copies (J : Type v) [Fintype J] (T : Tensor Real X) : Tensor Real (Copies J X) :=
  blocks (A := fun _ : J => X) (fun _ => T)

/-- Sum of the images of the individual copies. -/
def batch (f : J -> LocalMap Real X Y) (T : Tensor Real X) : Tensor Real Y :=
  fun y => Finset.univ.sum fun j => act (f j) T y

theorem fold_batch (f : J -> LocalMap Real X Y) (T : Tensor Real X) :
    act (foldMap (A := fun _ : J => X) f) (copies J T) = batch f T :=
  actBlocks (A := fun _ : J => X) f (fun _ => T)

/-- An exact equivalence with the height-bounded direct-copy restriction
used in the definition of the modular relation. -/
theorem copy_restriction (J : Type v) [Fintype J]
    (h : Nat) (T : Tensor Real X) (U : Tensor Real Y) :
    (Exists fun g : LocalMap Real (Copies J X) Y =>
      And (Bounded h g) (act g (copies J T) = U)) <->
    (Exists fun f : J -> LocalMap Real X Y =>
      And (forall j, Bounded h (f j)) (batch f T = U)) := by
  constructor
  next =>
    intro q
    refine Exists.intro (splitMap q.choose) (And.intro ?_ ?_)
    next => exact fun j i y x => q.choose_spec.1 i y (Sigma.mk j x)
    next =>
      rw [<- fold_batch]
      exact q.choose_spec.2
  next =>
    intro q
    refine Exists.intro (foldMap (A := fun _ : J => X) q.choose) (And.intro ?_ ?_)
    next => exact fun i y x => q.choose_spec.1 x.1 i y x.2
    next => exact (fold_batch q.choose T).trans q.choose_spec.2

omit [forall i, Fintype (X i)] in
/-- Each kernel element uses one matrix entry from each site. -/
theorem Bounded.kernel_height {f : LocalMap Real X Y} (hf : Bounded h f)
    (y : (i : A) -> Y i) (x : (i : A) -> X i) :
    Height (h * Fintype.card A) (kernel f y x) := by
  simpa only [Finset.card_univ, kernel] using
    height_product Finset.univ (fun i => f i (y i) (x i)) (fun i => hf i _ _)

variable [forall i, Fintype (Y i)] [Fintype K]

omit [Fintype A] [forall i, Fintype (X i)] in
/-- The term count for composition is local to this site. -/
theorem Bounded.compose_height {f : LocalMap Real X Y} {g : LocalMap Real Y Z}
    (hg : Bounded h g) (hf : Bounded b f)
    (size : forall i, (Fintype.card (Y i) : Real) <= 2 ^ a) :
    Bounded (h + b + a) (compose g f) := by
  intro i z x
  exact height_sum (fun y => g i z y * f i y x)
    (fun y => (hg i z y).mul (hf i y x)) (size i)

/-- The composed batch uses one label from each of the input batches. -/
theorem batch_compose (g : J -> LocalMap Real Y Z) (f : K -> LocalMap Real X Y)
    (T : Tensor Real X) :
    batch (fun jk : Prod J K => compose (g jk.1) (f jk.2)) T =
      batch g (batch f T) := by
  classical
  funext z
  unfold batch
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [actCompose]
  unfold act
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset K))]

end TensorGeometry.Modular

end
