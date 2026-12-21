/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ModularRestriction

/-!
# Finite substitution in the modular comparison

Use separate parameters for the number of copies, the intermediate
alphabet sizes, and the height of the maps. The required accuracy of
the inner approximation depends on the already fixed outer maps.
The height of the inner maps is not used to choose this accuracy.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Modular

open Sweep

universe u v w

variable {A : Type u} [Fintype A]
    {X Y Z : A -> Type v}
    [forall i, Fintype (X i)] [forall i, Fintype (Y i)] [forall i, Fintype (Z i)]
    {J K : Type v} [Fintype J] [Fintype K] {h a b d m : Nat}

open Classical in
/-- A local bound on all alphabets also bounds the entire assignment space. -/
theorem card_inputs (size : forall i, (Fintype.card (Y i) : Real) <= (2 : Real) ^ a) :
    (Fintype.card ((i : A) -> Y i) : Real) <= (2 : Real) ^ (a * Fintype.card A) := by
  have hyp (i : A) : Fintype.card (Y i) <= (2 : Nat) ^ a := by
    exact_mod_cast size i
  have eq : Fintype.card ((i : A) -> Y i) <= (2 : Nat) ^ (a * Fintype.card A) := by
    rw [Fintype.card_pi, pow_mul]
    have p := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hyp i)
    simpa only [Finset.prod_const, Finset.card_univ] using p
  exact_mod_cast eq

omit [forall i, Fintype (X i)] in
/-- One application pays for the kernel, all input coordinates and
the common label, with the same bound at every output. -/
theorem push_error (f : J -> LocalMap Real Y X)
    (height : forall j, Bounded h (f j))
    (size : forall i, (Fintype.card (Y i) : Real) <= (2 : Real) ^ a)
    (count : (Fintype.card J : Real) <= (2 : Real) ^ m)
    {U V : Tensor Real Y}
    (err : forall y, Approx (h * Fintype.card A + (d + m + a * Fintype.card A))
      (U y) (V y)) (x : (i : A) -> X i) :
    Approx d (batch f U x) (batch f V x) := by
  classical
  unfold batch
  apply approx_sum count
  intro j
  unfold act
  exact approx_sum (f := fun y => kernel (f j) x y * U y)
    (g := fun y => kernel (f j) x y * V y) (card_inputs size)
    (fun y => (err y).scale ((height j).kernel_height x y))

/-- Witnesses at one power. The label can be any finite type of the
same universe as the site alphabets. The cardinal bound is real. -/
def Test (L : Real) (h d : Nat) (T : Tensor Real X) (U : Tensor Real Y) : Prop :=
  Exists fun J : Type v => Exists fun _ : Fintype J =>
    And ((Fintype.card J : Real) <= L)
      (Exists fun f : J -> LocalMap Real Y X =>
        And (forall j, Bounded h (f j)) (forall x, Approx d (T x) (batch f U x)))

variable {L M : Real} {T : Tensor Real X} {U : Tensor Real Y} {V : Tensor Real Z}

omit [forall i, Fintype (X i)] in
theorem Test.weaken {n : Nat} (p : Test L h d T U) (le : n <= d) :
    Test L h n T U := by
  refine Exists.elim p (fun J hJ => ?_)
  refine Exists.elim hJ (fun inst state => ?_)
  refine Exists.intro J (Exists.intro inst (And.intro state.1 ?_))
  refine Exists.elim state.2 (fun f hf => ?_)
  exact Exists.intro f (And.intro hf.1 (fun x => (hf.2 x).weaken le))

omit [forall i, Fintype (X i)] in
/-- Finite form of transitivity. The outer witness is fixed before
requesting the accuracy of the inner witness. -/
theorem substitute (size : forall i, (Fintype.card (Y i) : Real) <= (2 : Real) ^ a)
    (count : L <= 2 ^ m) (outer : Test L h (d + 1) T U)
    (inner : Test M b (h * Fintype.card A + (d + 1 + m + a * Fintype.card A)) U V) :
    Test (L * M) (h + b + a) d T V := by
  refine Exists.elim outer (fun J hJ => ?_)
  refine Exists.elim hJ (fun instJ left => ?_)
  refine Exists.elim inner (fun K hK => ?_)
  refine Exists.elim hK (fun instK right => ?_)
  refine Exists.elim left.2 (fun g hg => ?_)
  refine Exists.elim right.2 (fun f hf => ?_)
  refine Exists.intro (Prod J K) (Exists.intro inferInstance (And.intro ?_ ?_))
  next =>
    rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul left.1 right.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans left.1)
  next =>
    refine Exists.intro (fun jk => compose (g jk.1) (f jk.2)) (And.intro ?_ ?_)
    next => exact fun jk => (hg.1 jk.1).compose_height (hf.1 jk.2) size
    next =>
      intro x
      rw [batch_compose]
      exact (hg.2 x).join (push_error g hg.1 size (left.1.trans count) hf.2 x)

end TensorGeometry.Modular

end
