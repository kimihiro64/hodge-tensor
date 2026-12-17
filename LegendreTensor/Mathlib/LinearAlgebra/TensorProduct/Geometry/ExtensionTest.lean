/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MixedPrices
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PlacedComparison

/-!
# A product test for extending tensor evaluations across placements

If the placement of an array is obtained from a direct sum, the two
blocks contribute arrays on the same placed alphabets. Pull each one
back to the original alphabets. This splits the restriction without
requiring the placement to preserve addition. Consequently only single
products need to be tested when extending a point with upper prices.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes

open SemiringComparison

universe u v w t r

variable {I : Type t} {S : Type u} {F : Type w} [Fintype I] [Fintype S] [Field F]
    {x : I -> S} {f : RingHom (Classes.{t, v, w} I F) NNReal}

open Classical in
/-- A joint restriction to a placed output splits over the source
    blocks, even when some indices coincide or some sites are unused. -/
theorem regroup_split (x : I -> S) (a : Classes.{t, v, w} I F)
    (b c : Classes.{u, max v t, w} S F) (h : regroup x a <= b+c) :
    Exists fun y => Exists fun z =>
      And (a <= y+z) (And (regroup x y <= b) (regroup x z <= c)) := by
  revert h
  refine induction a ?_
  intro A
  refine induction b ?_
  intro B
  refine induction c ?_
  intro C h
  change Restricts (placed A.coeff x) (direct B.coeff C.coeff) at h
  let g := h.choose
  let l := fun s y j => g s y (Sum.inl j)
  let r := fun s y j => g s y (Sum.inr j)
  let e := bundleEquiv A.alphabet x
  let L : Tensor F A.alphabet := fun z => act l B.coeff (e z)
  let R : Tensor F A.alphabet := fun z => act r C.coeff (e z)
  have he : L + R = A.coeff := by
    have eq := h.choose_spec
    rw [actDirect] at eq
    funext z
    have u := congrFun eq (e z)
    change L z + R z = A.coeff (e.symm (e z)) at u
    rw [Equiv.symm_apply_apply] at u
    exact u
  refine Exists.intro (ofTensor L) (Exists.intro (ofTensor R) (And.intro ?_
    (And.intro ?_ ?_)))
  next =>
    change Restricts A.coeff (direct L R)
    rw [<- he]
    exact Restricts.addDirect L R
  next =>
    change Restricts (placed L x) B.coeff
    refine Exists.intro l ?_
    funext z
    change act l B.coeff z = act l B.coeff (e (e.symm z))
    rw [Equiv.apply_symm_apply]
  next =>
    change Restricts (placed R x) C.coeff
    refine Exists.intro r ?_
    funext z
    change act r C.coeff z = act r C.coeff (e (e.symm z))
    rw [Equiv.apply_symm_apply]

open Classical in
private theorem placedUnit (x : I -> S) :
    regroup x (1 : Classes.{t, v, w} I F) = 1 := by
  let D : Presentation.{u, max v t, w} S F :=
    { alphabet := _, coeff := placed (Presentation.unit.{t, v, w} I F).coeff x }
  exact ofEquiv (A := D) (B := Presentation.unit S F)
    (fun s => Equiv.ofUnique (Bundle (fun _ : I => PUnit.{v+1}) x s)
      PUnit.{max v t + 1}) (fun _ => rfl)

/-- The extra site may forget the tag of a scalar multiplicity. -/
theorem regroup_nat_le (x : I -> S) (n : Nat) :
    regroup x (n : Classes.{t, v, w} I F) <= (n : Classes.{u, max v t, w} S F) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero]
    exact (ofRep_zero _ (fun _ => rfl)).le
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (regroup_add_le x _ _).trans (addMono ih (placedUnit x).le)

/-- The budget applies to every recoverable old class. -/
def RecoveryBound (x : I -> S) (f : RingHom (Classes.{t, v, w} I F) NNReal)
    (b : Classes.{u, max v t, w} S F) (z : Real) : Prop :=
  forall a, regroup x a <= b -> (f a : Real) <= z

variable {b c : Classes.{u, max v t, w} S F} {s z : Real}

/-- Different direct summands can use independently proved bounds. -/
theorem RecoveryBound.add (hf : Monotone f)
    (l : RecoveryBound x f b s) (r : RecoveryBound x f c z) :
    RecoveryBound x f (b+c) (s+z) := by
  intro a h
  have t := regroup_split x a b c h
  have g := t.choose_spec.choose_spec
  have le := NNReal.coe_le_coe.mpr (hf g.1)
  rw [map_add, NNReal.coe_add] at le
  exact le.trans (add_le_add (l _ g.2.1) (r _ g.2.2))

variable {J : Type r} {X : J -> Classes.{u, max v t, w} S F} {p : J -> Real}

private theorem distribute (hf : Monotone f) (e : Priced X p b s)
    (c : Classes.{u, max v t, w} S F) (z : Real)
    (h : forall d t, ExactWord X p (fun _ => True) d t ->
      RecoveryBound x f (d*c) (t*z)) :
    RecoveryBound x f (b*c) (s*z) := by
  induction e generalizing c z with
  | nat n => exact h _ _ (.nat n)
  | input i => exact h _ _ (.input i trivial)
  | add _ _ l r =>
    rw [add_mul, add_mul]
    exact RecoveryBound.add hf (l c z h) (r c z h)
  | @mul a b u v _ _ l r =>
    rw [mul_assoc, mul_assoc]
    apply l
    intro d t hd
    rw [mul_left_comm d, mul_left_comm t]
    apply r
    intro w q hw
    rw [<- mul_assoc, <- mul_assoc]
    exact h _ _ (hw.mul hd)

/-- A bound for each word implies the bound for every expression
    built from the same generators by addition and multiplication. -/
theorem RecoveryBound.polynomial (hf : Monotone f)
    (h : forall d t, ExactWord X p (fun _ => True) d t -> RecoveryBound x f d t)
    (e : Priced X p b s) : RecoveryBound x f b s := by
  have u := distribute (x := x) hf e 1 1 (fun d t hd => by simpa using h d t hd)
  simpa using u

private theorem recoverExact {E : J -> Prop}
    (l : forall j, E j -> Exists fun a => And (regroup x a <= X j) ((f a : Real) = p j))
    (e : ExactWord X p E b s) :
    Exists fun a => And (regroup x a <= b) ((f a : Real) = s) := by
  induction e with
  | nat n =>
    exact Exists.intro _ (And.intro (regroup_nat_le x n) (by rw [map_natCast,
      NNReal.coe_natCast]))
  | input i hi => exact l i hi
  | mul _ _ h k =>
    refine Exists.intro (h.choose*k.choose) (And.intro ?_ ?_)
    next => rw [regroup_mul]; exact mulMono h.choose_spec.1 k.choose_spec.1
    next => rw [map_mul, NNReal.coe_mul, h.choose_spec.2, k.choose_spec.2]

/-- Only pure products need to be checked if each marked target can
    already be recovered at its quoted value from the old space. -/
theorem mixed_of_recovery (hf : Monotone f) {E : J -> Prop}
    (l : forall j, E j -> Exists fun a => And (regroup x a <= X j) ((f a : Real) = p j))
    (h : forall d t, ExactWord X p (fun _ => True) d t -> RecoveryBound x f d t) :
    MixedComparison X p E := by
  intro a b y z ha hb u
  have t := recoverExact l ha
  rw [<- t.choose_spec.2]
  exact RecoveryBound.polynomial hf h hb _ (t.choose_spec.1.trans u)

/-- Products of old placed tensors and new resources. An old output
    recovered from any such product must fit its multiplicative budget. -/
def ExtensionTest (x : I -> S) (f : RingHom (Classes.{t, v, w} I F) NNReal)
    (X : J -> Classes.{u, max v t, w} S F) (p : J -> Real) : Prop :=
  forall d t, ExactWord (Sum.elim (regroup x) X) (Sum.elim (fun a => (f a : Real)) p)
    (fun _ => True) d t -> RecoveryBound x f d t

variable [Nonempty S]

/-- A necessary and sufficient product test for one point on the new
    sites to preserve all old evaluations and meet all the new caps.
    No additive embedding of the old tensor classes is assumed. -/
theorem exists_extension_iff (x : I -> S) (f : RingHom (Classes.{t, v, w} I F) NNReal)
    (hf : Monotone f) (X : J -> Classes.{u, max v t, w} S F) (p : J -> Real)
    (hp : forall j, 0 <= p j) :
    (Exists fun g : RingHom (Classes.{u, max v t, w} S F) NNReal =>
      And (Monotone g) (And (forall a, g (regroup x a) = f a)
        (forall j, (g (X j) : Real) <= p j))) <-> ExtensionTest x f X p := by
  let Y := Sum.elim (regroup x) X
  let q := Sum.elim (fun a => (f a : Real)) p
  let E : Sum (Classes.{t, v, w} I F) J -> Prop :=
    Sum.elim (fun _ => True) (fun _ => False)
  constructor
  case mp =>
    intro h d t hd a ha
    let g := h.choose
    let G := NNReal.toRealHom.comp g
    have up (j) : G (Y j) <= q j := by
      cases j with
      | inl b => exact (NNReal.coe_le_coe.mpr (h.choose_spec.2.1 b).le)
      | inr j => exact h.choose_spec.2.2 j
    have le := NNReal.coe_le_coe.mpr (h.choose_spec.1 ha)
    rw [h.choose_spec.2.1] at le
    exact le.trans (hd.priced.sound G (fun z => (g z).2) up)
  case mpr =>
    intro h
    have nonneg (j) : 0 <= q j := by
      cases j with
      | inl a => exact (f a).2
      | inr j => exact hp j
    have lift (j) (hj : E j) :
        Exists fun a => And (regroup x a <= Y j) ((f a : Real) = q j) := by
      cases j with
      | inl a => exact Exists.intro a (And.intro le_rfl rfl)
      | inr j => exact False.elim hj
    have m : MixedComparison Y q E := mixed_of_recovery hf lift h
    have e := (exists_mixed_iff Y q E nonneg).mpr m
    exact Exists.intro e.choose (And.intro e.choose_spec.1
      (And.intro (fun a => NNReal.eq (e.choose_spec.2.2 (Sum.inl a) trivial))
        (fun j => e.choose_spec.2.1 (Sum.inr j))))

end TensorGeometry.Classes
