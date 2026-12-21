/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import HodgeConjecture.Statement
import LegendreTensor.Mathlib.LinearAlgebra.PairedRecovery
import LegendreTensor.Proof.Hodge.GoelReduction
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# The rational Hodge conjecture and paired cycle recovery

The field actions and the realization of Goel's input are hypotheses.
Interpreting the linear actions as the geometric ones requires a comparison
with algebraic de Rham and etale cohomology, including Tate normalizations.
This file proves no existence of those actions or of the required cycles.
-/

set_option autoImplicit false

noncomputable section

namespace LegendreTensor.Hodge

/-- The rational Betti space after extension of scalars to the 2-adics. -/
abbrev Two (V : Type) [AddCommGroup V] [Module Rat V] :=
  TensorProduct Rat (Padic 2) V

/-- Automorphisms of the complex field. Continuity is not required. -/
abbrev AutoC := RingEquiv Complex Complex

variable {V : Type} [AddCommGroup V] [Module Rat V]

/-- The natural map from rational to 2-adic coefficients. -/
def twoMap (V : Type) [AddCommGroup V] [Module Rat V] : HomQ V (Two V) :=
  TensorProduct.mk Rat (Padic 2) V 1

variable {D : Type 1} [AddCommGroup D] [Module Rat D]
    {W : AutoC -> Type} [forall s, AddCommGroup (W s)] [forall s, Module Rat (W s)]
    {L : AutoC -> Type 1} [forall s, AddCommGroup (L s)] [forall s, Module Rat (L s)]

/-- Both comparisons must come from the same rational class. -/
def targetMap (d : HomQ V D) : HomQ V (Prod D (Two V)) :=
  d.prod (twoMap V)

/-- Linear comparison data. The proof uses only the rational part of the de Rham action. -/
structure Actions (V : Type) (D : Type 1) (W : AutoC -> Type) (L : AutoC -> Type 1)
    [AddCommGroup V] [Module Rat V] [AddCommGroup D] [Module Rat D]
    [forall s, AddCommGroup (W s)] [forall s, Module Rat (W s)]
    [forall s, AddCommGroup (L s)] [forall s, Module Rat (L s)] where
  /-- Transport of normalized de Rham classes. -/
  dr : forall s, LinearEquiv (RingHom.id Rat) D (L s)
  /-- Transport after extension to 2-adic coefficients. -/
  two : forall s, LinearEquiv (RingHom.id (Padic 2)) (Two V) (Two (W s))

/-- Transport both realizations of the same source class. -/
def sourceMap (d : HomQ V D) (c : Actions V D W L) (s : AutoC) :
    HomQ V (Prod (L s) (Two (W s))) :=
  ((c.dr s).toLinearMap.comp d).prod
    (((c.two s).toLinearMap.restrictScalars Rat).comp (twoMap V))

variable (H A : Submodule Rat V) (d : HomQ V D) (T : forall s, Submodule Rat (W s))
    (b : forall s, HomQ (W s) (L s))

/-- Input required on a generating family modulo cycle classes. -/
structure Presentation where
  /-- One family of comparison maps for every generator. -/
  action : Actions V D W L
  /-- Representatives of generators modulo the known cycles. -/
  generators : Set V
  /-- The representatives are Hodge classes. -/
  inside : forall x, Membership.mem generators x -> Membership.mem H x
  /-- Any remaining Hodge class is a linear combination modulo cycles. -/
  generates : H <= Max.max A (Submodule.span Rat generators)
  /-- Compatible inputs to the conditional absolute Hodge theorem. -/
  realize : forall x, Membership.mem generators x -> forall s,
    Realized (T s) (sourceMap d action s) (targetMap (b s)) x

/-- Fixed directions precede the precision parameter. The output lies in the cycle span. -/
def Recovery (P : Presentation H A d T b) : Prop :=
  forall x, Membership.mem H x ->
    (forall s, Exists fun y => And (Membership.mem (T s) y)
      (And (b s y = P.action.dr s (d x))
        (twoMap (W s) y = P.action.two s (twoMap V x)))) ->
    Exists fun m : Nat => Exists fun g : Fin m -> V => forall B, A.DyadicApprox x g B

/-- Use Goel on generators and recover membership by simultaneous approximation. -/
theorem recover_iff (P : Presentation H A d T b) : H <= A <-> Recovery H A d T b P := by
  constructor
  next =>
    intro h x hx _
    exact Exists.intro 0 (Exists.intro (fun _ => 0)
      ((Submodule.mem_iff_dyadicApprox _ _ _).mp (h hx)))
  next =>
    intro h
    apply (reduce_modulo_cycles H A T (sourceMap d P.action) (fun s => targetMap (b s))
      P.generators P.generates P.inside P.realize).mpr
    intro x hx
    have data := Submodule.mem_inf.mp hx
    have hits : forall s, Exists fun y => And (Membership.mem (T s) y)
        (And (b s y = P.action.dr s (d x))
          (twoMap (W s) y = P.action.two s (twoMap V x))) := by
      intro s
      have hit := (Submodule.mem_iInf _).mp data.2 s
      refine Exists.elim (Submodule.mem_map.mp (Submodule.mem_comap.mp hit)) (fun y hy => ?_)
      exact Exists.intro y (And.intro hy.1
        (And.intro (congrArg Prod.fst hy.2) (congrArg Prod.snd hy.2)))
    refine Exists.elim (h x data.1 hits) (fun m hm => ?_)
    exact Exists.elim hm (fun g hg => (Submodule.mem_iff_dyadicApprox _ _ g).mpr hg)

end LegendreTensor.Hodge

end

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace LegendreTensor.Hodge

noncomputable section

/-- Schemes over the complex field in the upstream convention. -/
abbrev Base := Over (Spec (CommRingCat.of Complex))

variable (X : Base) (p : Nat) (s : AutoC)

/-- Change the structure map by the inverse automorphism, keeping the underlying scheme. -/
def conjX := (Over.map (Spec.map s.symm.toCommRingCatIso.hom)).obj X

instance conjIntegral [IsIntegral X.left] : IsIntegral (conjX X s).left :=
  inferInstanceAs (IsIntegral X.left)

instance conjSmooth [Smooth X.hom] : Smooth (conjX X s).hom :=
  inferInstanceAs (Smooth (CategoryStruct.comp X.hom (Spec.map s.symm.toCommRingCatIso.hom)))

variable [IsIntegral X.left] [Smooth X.hom]

variable [IsProjective X.hom]

/-- Use the actual upstream Hodge classes, period map and component cycle span. -/
abbrev GeometricInput :=
  Presentation (hodgeClasses Rat X p) (algebraicCycleClassSpan X p)
    (fieldToDeRhamCohomologyLinear Rat X (2 * p))
    (fun s : AutoC => hodgeClasses Rat (conjX X s) p)
    (fun s => fieldToDeRhamCohomologyLinear Rat (conjX X s) (2 * p))

-- Kernel comparison unfolds the two sheaf cohomology models at this specialization.
set_option maxHeartbeats 1550000 in
/-- Conditional reduction in every dimension and codimension. -/
theorem full_reduction
    (P : forall (Y : Base) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
      (q : Nat), GeometricInput Y q) :
    HodgeConjecture <->
      forall (Y : Base) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat), Recovery _ _ _ _ _ (P Y q) := by
  constructor
  next =>
    intro h Y _ _ _ q
    exact (recover_iff _ _ _ _ _ (P Y q)).mp (h Y q)
  next =>
    intro h
    unfold HodgeConjecture
    intro Y _ _ _ q
    exact (recover_iff _ _ _ _ _ (P Y q)).mpr (h Y q)

end

end LegendreTensor.Hodge
