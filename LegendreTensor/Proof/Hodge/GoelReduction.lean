/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
module

public import AbsoluteHodge.Paper.Statements
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# A reduction using simultaneous rational conjugates

Use Dave Goel's Theorem 1.1 on generators modulo known cycle classes.
For each conjugation test, a single class has to match both comparisons.
The test maps stay fixed when adding the generators. Auxiliary spaces
and the input of Theorem 1.1 may change with the generator and the test.

The geometric construction of those inputs and algebraicity of the
resulting simultaneous locus are separate obligations.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LegendreTensor.Hodge

open AbsoluteHodge

universe u v w s t

/-- Rational linear maps, allowing different universe levels. -/
abbrev HomQ (X : Type u) (Y : Type v) [AddCommGroup X] [Module Rat X]
    [AddCommGroup Y] [Module Rat Y] := LinearMap (RingHom.id Rat) X Y

variable {V : Type u} [AddCommGroup V] [Module Rat V]

section Comparison

variable {W : Type v} {D : Type w} {E : Type s}
    [AddCommGroup W] [Module Rat W] [AddCommGroup D] [Module Rat D]
    [AddCommGroup E] [Module Rat E]

/-- Preimage of the *paired* image of the target Hodge space. -/
def pairedLocus (T : Submodule Rat W) (a : HomQ V (Prod D E)) (b : HomQ W (Prod D E)) :
    Submodule Rat V :=
  (T.map b).comap a

/-- A realization of one generator. The comparison maps on the two
outer spaces have to intertwine the supplied input on all vectors.
Fields 22 and 24 of the pinned input record are the de Rham and
2-adic conjugation maps on X, respectively. -/
inductive Realized (T : Submodule Rat W) (a : HomQ V (Prod D E)) (b : HomQ W (Prod D E)) :
    V -> Prop where
  | of_input
      {VX VXsig VY1 VY2 VXdR VXsigdR VY1dR VY2dR VXet VXsiget VY1et VY2et : Type}
      [AddCommGroup VX] [Module Rat VX]
      [AddCommGroup VXsig] [Module Rat VXsig]
      [AddCommGroup VY1] [Module Rat VY1]
      [AddCommGroup VY2] [Module Rat VY2]
      [AddCommGroup VXdR] [Module Rat VXdR]
      [AddCommGroup VXsigdR] [Module Rat VXsigdR]
      [AddCommGroup VY1dR] [Module Rat VY1dR]
      [AddCommGroup VY2dR] [Module Rat VY2dR]
      [AddCommGroup VXet] [Module Rat VXet]
      [AddCommGroup VXsiget] [Module Rat VXsiget]
      [AddCommGroup VY1et] [Module Rat VY1et]
      [AddCommGroup VY2et] [Module Rat VY2et]
      (inp : AbsoluteHodgeInput VX VXsig VY1 VY2 VXdR VXsigdR VY1dR VY2dR
        VXet VXsiget VY1et VY2et)
      (l : HomQ VX V) (r : HomQ VXsig W)
      (d : HomQ VXsigdR D) (e : HomQ VXsiget E)
      (preserves : forall y, Membership.mem inp.HdgXsig y -> Membership.mem T (r y))
      (source : forall x, a (l x) =
        (d (inp.22 (inp.cX x)), e (inp.24 (inp.compX x))))
      (target : forall y, b (r y) = (d (inp.cXsig y), e (inp.compXsig y))) :
      Realized T a b (l inp.v)

/-- The rational witness given by Goel works for both realizations at once. -/
theorem Realized.mem {T : Submodule Rat W} {a : HomQ V (Prod D E)}
    {b : HomQ W (Prod D E)} {x : V} (p : Realized T a b x) :
    Membership.mem (pairedLocus T a b) x := by
  cases p with
  | of_input inp l r d e preserves source target =>
    have result := thm_1_1_absolute_hodge_and_2adic inp
    refine Exists.elim result.2 (fun y hy => ?_)
    apply Submodule.mem_comap.mpr
    refine Submodule.mem_map.mpr (Exists.intro (r y) (And.intro (preserves y hy.1) ?_))
    rw [target, source, hy.2.1, hy.2.2.1]

end Comparison

section Family

variable {J : Type t} {W : J -> Type v} {D : J -> Type w} {E : J -> Type s}
    [forall j, AddCommGroup (W j)] [forall j, Module Rat (W j)]
    [forall j, AddCommGroup (D j)] [forall j, Module Rat (D j)]
    [forall j, AddCommGroup (E j)] [forall j, Module Rat (E j)]

/-- To prove H lies in A it is enough to test the Hodge classes matching
both comparisons at every index. Goel data are needed only for a family
that spans H modulo A. Neither finite generation nor A <= H is assumed. -/
theorem reduce_modulo_cycles (H A : Submodule Rat V)
    (T : forall j, Submodule Rat (W j)) (a : forall j, HomQ V (Prod (D j) (E j)))
    (b : forall j, HomQ (W j) (Prod (D j) (E j))) (G : Set V)
    (generates : H <= Max.max A (Submodule.span Rat G))
    (inside : forall x, Membership.mem G x -> Membership.mem H x)
    (realize : forall x, Membership.mem G x -> forall j, Realized (T j) (a j) (b j) x) :
    H <= A <->
      Min.min H (iInf fun j => pairedLocus (T j) (a j) (b j)) <= A := by
  constructor
  next => exact fun h => le_trans inf_le_left h
  next =>
    intro test
    apply le_trans generates
    apply sup_le le_rfl
    apply Submodule.span_le.mpr
    intro x hx
    apply test
    refine Submodule.mem_inf.mpr (And.intro (inside x hx) ?_)
    exact (Submodule.mem_iInf _).mpr (fun j => (realize x hx j).mem)

end Family

end LegendreTensor.Hodge

end

end
