/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Restriction

/-!
# The commutative semiring of tensor restrictions

Section 3 of OpenAI, Arithmetic tensor geometry (December 11, 2026).
Work with finite coordinate alphabets over any commutative semiring.
Direct sum uses a separate binary tag at every site. Grouped product
pairs the two input symbols at each site. The order on equivalence
classes places the output of a local restriction below its input.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {S : Type u} {R : Type w} {X Y Z D : S -> Type v}
    [CommSemiring R] [Fintype S] [forall s, Fintype (X s)]

/-- Relabel the local basis vectors, adding coefficients on collisions. -/
def push (e : (s : S) -> X s -> Y s) (T : Tensor R X) : Tensor R Y :=
  act (send R e) T

/-- An unchanged alphabet gives the original array. -/
theorem pushId (T : Tensor R X) : push (fun _ x => x) T = T := actIdentity T

/-- All fibers of a zero array have sum zero, including the empty fibers. -/
theorem pushZero (e : (s : S) -> X s -> Y s) :
    push e (fun _ => (0 : R)) = fun _ => 0 := by
  classical
  funext y
  simp [push, act]

variable [forall s, Fintype (Y s)]

/-- Restriction after relabelling takes the corresponding matrix columns. -/
theorem actPush (g : LocalMap R Y Z) (e : (s : S) -> X s -> Y s) (T : Tensor R X) :
    act g (push e T) = act (fun s z x => g s z (e s x)) T := by
  unfold push
  rw [<- actCompose]
  congr 1
  funext s z x
  classical
  simp [compose, send, mul_ite]

/-- Local relabellings compose even when several symbols merge. -/
theorem pushPush (g : (s : S) -> Y s -> Z s) (e : (s : S) -> X s -> Y s)
    (T : Tensor R X) :
    push g (push e T) = push (fun s x => g s (e s x)) T :=
  actPush (send R g) e T

omit [forall s, Fintype (Y s)] in
/-- A change of local basis labels preserves the corresponding entries. -/
theorem pushEquiv (e : (s : S) -> Equiv (X s) (Y s)) (T : Tensor R X)
    (x : (s : S) -> X s) :
    push (fun s => e s) T (fun s => e s (x s)) = T x := by
  classical
  have h (z : (s : S) -> X s) :
      (fun s => e s (z s)) = (fun s => e s (x s)) <-> z = x := by
    exact Iff.intro (fun h => funext fun s => (e s).injective (congrFun h s))
      (fun h => congrArg (fun t s => e s (t s)) h)
  simp [push, act, kernelSend, h]

/-- Regrouping independent symbols commutes with deterministic relabelling. -/
theorem pushTensor (e : (s : S) -> X s -> Z s) (f : (s : S) -> Y s -> D s)
    (T : Tensor R X) (U : Tensor R Y) :
    push (fun s p => (e s p.1, f s p.2)) (tensor T U) = tensor (push e T) (push f U) := by
  unfold push
  rw [<- actTensor]
  congr 1
  funext s p q
  cases p with
  | mk a b =>
    by_cases ha : e s q.1 = a <;> by_cases hb : f s q.2 = b <;>
      simp [send, tensorMap, ha, hb]

/-- Direct sum records the same source block at all sites. -/
def direct (T : Tensor R X) (U : Tensor R Y) : Tensor R (fun s => Sum (X s) (Y s)) :=
  push (fun _ => Sum.inl) T + push (fun _ => Sum.inr) U

/-- A map on a direct sum acts by its two families of columns. -/
theorem actDirect (g : LocalMap R (fun s => Sum (X s) (Y s)) Z)
    (T : Tensor R X) (U : Tensor R Y) :
    act g (direct T U) =
      act (fun s z x => g s z (Sum.inl x)) T + act (fun s z y => g s z (Sum.inr y)) U := by
  classical
  rw [<- actPush g (fun _ => Sum.inl) T, <- actPush g (fun _ => Sum.inr) U]
  funext z
  simp [act, direct, mul_add, Finset.sum_add_distrib]

/-- In particular, relabelling can fold or permute blocks. -/
theorem pushDirect (g : (s : S) -> Sum (X s) (Y s) -> Z s)
    (T : Tensor R X) (U : Tensor R Y) :
    push g (direct T U) =
      push (fun s x => g s (Sum.inl x)) T + push (fun s y => g s (Sum.inr y)) U :=
  actDirect (send R g) T U

omit [forall s, Fintype (Y s)] in
/-- Adding arrays can erase information. The direct sum always restricts to the sum. -/
theorem Restricts.addDirect (T U : Tensor R X) : Restricts (T + U) (direct T U) := by
  let f : (s : S) -> Sum (X s) (X s) -> X s := fun _ => Sum.elim id id
  refine Exists.intro (send R f) ?_
  change push f (direct T U) = _
  rw [pushDirect]
  exact congr (congrArg (fun a b => a + b) (pushId T)) (pushId U)

/-- Restrictions in the two summands combine into a single local map. -/
theorem Restricts.directSum [forall s, Fintype (Z s)] [forall s, Fintype (D s)]
    {T : Tensor R X} {U : Tensor R Y} {V : Tensor R Z} {W : Tensor R D}
    (h : Restricts V T) (k : Restricts W U) :
    Restricts (direct V W) (direct T U) := by
  have l : Restricts (push (Y := fun s => Sum (Z s) (D s)) (fun _ => Sum.inl) V) T :=
    Restricts.trans (Exists.intro (send R (fun _ => Sum.inl)) rfl) h
  have r : Restricts (push (Y := fun s => Sum (Z s) (D s)) (fun _ => Sum.inr) W) U :=
    Restricts.trans (Exists.intro (send R (fun _ => Sum.inr)) rfl) k
  refine Exists.intro (fun s z => Sum.elim (l.choose s z) (r.choose s z)) ?_
  rw [actDirect]
  exact congr (congrArg (fun a => (fun b => a + b)) l.choose_spec) r.choose_spec

/-- An array packaged with its finite coordinate alphabets. -/
structure Presentation (S : Type u) (R : Type w) where
  /-- The basis labels at each site. -/
  alphabet : S -> Type v
  /-- Every local alphabet has a finite enumeration. -/
  [finite : forall s, Fintype (alphabet s)]
  /-- One coefficient for each simultaneous assignment of basis labels. -/
  coeff : Tensor R alphabet

attribute [instance] Presentation.finite

namespace Presentation

variable (A B C : Presentation.{u, v, w} S R)

/-- The disjoint alphabets of two input presentations. -/
def sum : Presentation.{u, v, w} S R := { alphabet := _, coeff := direct A.coeff B.coeff }

/-- The product alphabet, grouping corresponding sites. -/
def prod : Presentation.{u, v, w} S R := { alphabet := _, coeff := tensor A.coeff B.coeff }

/-- Empty alphabets represent the zero tensor. -/
def empty (S : Type u) (R : Type w) [Zero R] : Presentation.{u, v, w} S R where
  alphabet _ := PEmpty
  coeff _ := 0

/-- A single symbol at each site and coefficient one. -/
def unit (S : Type u) (R : Type w) [One R] : Presentation.{u, v, w} S R where
  alphabet _ := PUnit
  coeff _ := 1

/-- Presentations are identified exactly when each restricts to the other. -/
def mutualRestriction (S : Type u) (R : Type w) [Fintype S] [CommSemiring R] :
    Setoid (Presentation.{u, v, w} S R) where
  r A B := And (Restricts A.coeff B.coeff) (Restricts B.coeff A.coeff)
  iseqv := {
    refl A := And.intro (Restricts.refl A.coeff) (Restricts.refl A.coeff)
    symm h := h.symm
    trans h k := And.intro (h.1.trans k.1) (k.2.trans h.2)
  }

end Presentation

/-- The space of tensor classes for the restriction order. -/
def Classes (S : Type u) (R : Type w) [Fintype S] [CommSemiring R] :=
  Quotient (Presentation.mutualRestriction.{u, v, w} S R)

namespace Classes

/-- The restriction class of a presentation. -/
def ofRep (A : Presentation.{u, v, w} S R) : Classes.{u, v, w} S R :=
  Quotient.mk (Presentation.mutualRestriction S R) A

variable {A B C : Presentation.{u, v, w} S R}

/-- Reversible local relabelling is invisible on restriction classes. -/
theorem ofPush (e : (s : S) -> Equiv (A.alphabet s) (B.alphabet s))
    (h : push (fun s => e s) A.coeff = B.coeff) : ofRep A = ofRep B := by
  apply Quotient.sound
  refine And.intro (Exists.intro (send R (fun s => (e s).symm)) ?_)
    (Exists.intro (send R (fun s => e s)) h)
  change push _ B.coeff = A.coeff
  rw [<- h, pushPush]
  simp only [Equiv.symm_apply_apply, pushId]

/-- Match tensor entries in corresponding bases. -/
theorem ofEquiv (e : (s : S) -> Equiv (A.alphabet s) (B.alphabet s))
    (h : forall x, A.coeff x = B.coeff (fun s => e s (x s))) : ofRep A = ofRep B := by
  apply ofPush e
  funext y
  have t := (pushEquiv e A.coeff (fun s => (e s).symm (y s))).trans (h _)
  simpa only [Equiv.apply_symm_apply] using t

/-- Induction over tensor classes via a presentation with arbitrary alphabets. -/
@[elab_as_elim]
theorem induction {P : Classes.{u, v, w} S R -> Prop} (a : Classes.{u, v, w} S R)
    (h : forall A, P (ofRep A)) : P a :=
  Quotient.inductionOn a h

private def liftPair {M : Sort*} (f : Presentation.{u, v, w} S R -> Presentation.{u, v, w} S R -> M)
    (h : forall A B C D : Presentation.{u, v, w} S R,
        Restricts A.coeff B.coeff -> Restricts B.coeff A.coeff ->
        Restricts C.coeff D.coeff -> Restricts D.coeff C.coeff -> f A C = f B D) :
    Classes.{u, v, w} S R -> Classes.{u, v, w} S R -> M := by
  refine Quotient.lift (fun A => Quotient.lift (f A) ?_) ?_
  case refine_1 =>
    intro C D k
    exact h A A C D (Restricts.refl _) (Restricts.refl _) k.1 k.2
  case refine_2 =>
    intro A B k
    funext c
    refine Quotient.inductionOn c ?_
    intro C
    exact h A B C C k.1 k.2 (Restricts.refl _) (Restricts.refl _)

instance instZero : Zero (Classes.{u, v, w} S R) := { zero := ofRep (Presentation.empty S R) }

instance instOne : One (Classes.{u, v, w} S R) := { one := ofRep (Presentation.unit S R) }

instance instAdd : Add (Classes.{u, v, w} S R) where
  add := liftPair (fun A B => ofRep (A.sum B)) fun _ _ _ _ ab ba cd dc =>
    Quotient.sound (And.intro (ab.directSum cd) (ba.directSum dc))

instance instMul : Mul (Classes.{u, v, w} S R) where
  mul := liftPair (fun A B => ofRep (A.prod B)) fun _ _ _ _ ab ba cd dc =>
    Quotient.sound (And.intro (ab.tensorProd cd) (ba.tensorProd dc))

instance instLE : LE (Classes.{u, v, w} S R) where
  le := liftPair (fun A B => Restricts A.coeff B.coeff) fun _ _ _ _ ab ba cd dc =>
    propext (Iff.intro (fun h => (ba.trans h).trans cd) (fun h => (ab.trans h).trans dc))

/-- The order compares actual representatives, with the output on the left. -/
theorem ofRep_le : ofRep A <= ofRep B <-> Restricts A.coeff B.coeff := Iff.rfl

/-- Addition is simultaneous disjoint union in all alphabets. -/
theorem ofRep_add : ofRep A + ofRep B = ofRep (A.sum B) := rfl

/-- Multiplication groups the two alphabets at each site. -/
theorem ofRep_mul : ofRep A * ofRep B = ofRep (A.prod B) := rfl

instance instPartialOrder : PartialOrder (Classes.{u, v, w} S R) where
  le_refl a := by
    induction a using induction with
    | h A => exact Restricts.refl A.coeff
  le_trans a b c := by
    induction a using induction with
    | h A =>
      induction b using induction with
      | h B =>
        induction c using induction with
        | h C =>
          simp only [ofRep_le]
          exact fun h k => h.trans k
  le_antisymm a b := by
    induction a using induction with
    | h A =>
      induction b using induction with
      | h B =>
        simp only [ofRep_le]
        exact fun h k => Quotient.sound (And.intro h k)

private theorem addSwap (a b : Classes.{u, v, w} S R) : a + b = b + a := by
  refine induction a ?_
  intro A
  refine induction b ?_
  intro B
  rw [ofRep_add, ofRep_add]
  apply ofPush (fun _ => Equiv.sumComm _ _)
  unfold Presentation.sum
  dsimp only
  rw [pushDirect]
  exact add_comm _ _

private theorem addAssoc (a b c : Classes.{u, v, w} S R) :
    a + b + c = a + (b + c) := by
  refine induction a ?_
  intro A
  refine induction b ?_
  intro B
  refine induction c ?_
  intro C
  simp only [ofRep_add]
  apply ofPush (fun _ => Equiv.sumAssoc _ _ _)
  unfold Presentation.sum
  dsimp only
  rw [pushDirect, pushDirect, add_assoc]
  conv =>
    rhs
    rw [direct, pushDirect]
  rfl

private theorem addEmpty (a : Classes.{u, v, w} S R) : a + 0 = a := by
  refine induction a ?_
  intro A
  change ofRep (A.sum (Presentation.empty S R)) = ofRep A
  apply ofPush (fun s => Equiv.sumEmpty (A.alphabet s) PEmpty.{v+1})
  unfold Presentation.sum Presentation.empty
  dsimp only
  rw [pushDirect, pushZero]
  funext x
  rw [Pi.add_apply, add_zero]
  exact congrFun (pushId A.coeff) x

private theorem mulSwap (a b : Classes.{u, v, w} S R) : a * b = b * a := by
  refine induction a ?_
  intro A
  refine induction b ?_
  intro B
  rw [ofRep_mul, ofRep_mul]
  apply ofEquiv (fun _ => Equiv.prodComm _ _)
  intro x
  exact mul_comm _ _

private theorem mulAssoc (a b c : Classes.{u, v, w} S R) :
    a * b * c = a * (b * c) := by
  refine induction a ?_
  intro A
  refine induction b ?_
  intro B
  refine induction c ?_
  intro C
  simp only [ofRep_mul]
  apply ofEquiv (fun _ => Equiv.prodAssoc _ _ _)
  intro x
  exact mul_assoc _ _ _

private theorem mulUnit (a : Classes.{u, v, w} S R) : a * 1 = a := by
  refine induction a ?_
  intro A
  change ofRep (A.prod (Presentation.unit S R)) = ofRep A
  apply ofEquiv (fun _ => Equiv.prodPUnit _)
  intro x
  exact mul_one _

private theorem mulEmpty (a : Classes.{u, v, w} S R) : a * 0 = 0 := by
  refine induction a ?_
  intro A
  change ofRep (A.prod (Presentation.empty S R)) = ofRep (Presentation.empty S R)
  apply ofEquiv (fun s => Equiv.equivOfIsEmpty (Prod (A.alphabet s) PEmpty.{v+1}) PEmpty.{v+1})
  intro x
  exact mul_zero _

private theorem mulDirect (a b c : Classes.{u, v, w} S R) :
    a * (b + c) = a * b + a * c := by
  refine induction a ?_
  intro A
  refine induction b ?_
  intro B
  refine induction c ?_
  intro C
  simp only [ofRep_add, ofRep_mul]
  symm
  apply ofPush (fun _ => (Equiv.prodSumDistrib _ _ _).symm)
  unfold Presentation.prod Presentation.sum
  dsimp only
  rw [pushDirect]
  let l : (s : S) -> B.alphabet s -> Sum (B.alphabet s) (C.alphabet s) :=
    fun _ => Sum.inl
  let r : (s : S) -> C.alphabet s -> Sum (B.alphabet s) (C.alphabet s) :=
    fun _ => Sum.inr
  have hl := pushTensor (fun _ x => x) l A.coeff B.coeff
  have hr := pushTensor (fun _ x => x) r A.coeff C.coeff
  rw [pushId] at hl hr
  refine (congr (congrArg (fun a b => a + b) hl) hr).trans ?_
  funext x
  exact (mul_add _ _ _).symm

/-- The commutative semiring of mutual restriction classes. -/
instance instCommSemiring : CommSemiring (Classes.{u, v, w} S R) where
  add_assoc := addAssoc
  zero_add a := (addSwap _ _).trans (addEmpty a)
  add_zero := addEmpty
  nsmul := nsmulRec
  add_comm := addSwap
  mul_assoc := mulAssoc
  one_mul a := (mulSwap _ _).trans (mulUnit a)
  mul_one := mulUnit
  zero_mul a := (mulSwap _ _).trans (mulEmpty a)
  mul_zero := mulEmpty
  left_distrib := mulDirect
  right_distrib a b c := by rw [mulSwap, mulDirect, mulSwap c a, mulSwap c b]
  mul_comm := mulSwap

/-- Addition respects the restriction order simultaneously in both inputs. -/
theorem addMono {a b c d : Classes.{u, v, w} S R} (h : a <= b) (k : c <= d) :
    a + c <= b + d := by
  revert h k
  refine induction a ?_
  intro A
  refine induction b ?_
  intro B
  refine induction c ?_
  intro C
  refine induction d ?_
  intro D
  simp only [ofRep_add, ofRep_le]
  exact fun h k => h.directSum k

/-- Grouped product respects the restriction order in both inputs. -/
theorem mulMono {a b c d : Classes.{u, v, w} S R} (h : a <= b) (k : c <= d) :
    a * c <= b * d := by
  revert h k
  refine induction a ?_
  intro A
  refine induction b ?_
  intro B
  refine induction c ?_
  intro C
  refine induction d ?_
  intro D
  simp only [ofRep_mul, ofRep_le]
  exact fun h k => h.tensorProd k

end Classes

end TensorGeometry

end
