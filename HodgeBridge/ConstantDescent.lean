/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import GermPeriods

/-!
# Local tests for coordinate actions modulo rational constants
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HomologicalComplex TopologicalSpace TopCat.Presheaf

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : Over (Spec (CommRingCat.of Complex)))
    [IsIntegral X.left] [Smooth X.hom] (p : Nat)
    (V : Opens (TopCat.of (ComplexPoint X)))

abbrev lowSample := (lowSections X p).obj (Opposite.op V)

def sampleGerm (u : lowSample X p V) (x : V) :=
  (lowSections X p).germ V x.val x.property u

/-- A germ reader only needs to give rational constants their usual
values. No multiplicativity, continuity or linearity is assumed. -/
def readsRationals (E : forall y : V, (lowSections X p).stalk y.val -> Complex) : Prop :=
  forall y : V, forall q : Rat, E y (rationalGerm X p y.val q) = q

variable (hp : 0 < p) (u : lowSample X p V) (x : V)

set_option maxHeartbeats 1300000 in
include hp in
/-- Vanishing at just one point gives a single rational constant
on all germs of a smaller neighborhood. -/
theorem locally_rational
    (kill : reduceGerm X p x.val (sampleGerm X p V u x) = 0) :
    Exists fun q : Rat => Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem W x.val /\ W <= V /\
        forall y : V, Membership.mem W y.val ->
          sampleGerm X p V u y = rationalGerm X p y.val q := by
  refine Exists.elim ((reduce_germ_zero X p hp x.val _).mp kill) fun q hq => ?_
  let F := lowSections X p
  let c := (rationalSections X p).app (Opposite.op V) q
  have eq : F.germ V x.val x.property u = F.germ V x.val x.property c :=
    hq.symm.trans (rational_as_germ X p x.val q V x.property)
  refine Exists.elim (F.germ_eq x.val x.property x.property u c eq) fun W hw =>
    Exists.elim hw fun hx hi => Exists.elim hi fun i hj =>
    Exists.elim hj fun j same =>
    Exists.intro q (Exists.intro W (And.intro hx (And.intro (leOfHom i) ?_)))
  intro y hy
  rw [rational_as_germ X p y.val q V y.property]
  exact (F.germ_res_apply i y.val hy u).symm.trans
    ((congrArg (fun a => F.germ W y.val hy a) same).trans
      (F.germ_res_apply j y.val hy c))

variable (E : forall y : V, (lowSections X p).stalk y.val -> Complex)
    (norm : readsRationals X p V E)

/-- A proposed multiplication is allowed to depend on the point.
Compatibility with the quotient is required only for elements
indistinguishable before multiplication. -/
def respectsReduction (y : V)
    (M : (lowSections X p).stalk y.val -> (lowSections X p).stalk y.val) : Prop :=
  M 0 = 0 /\ forall a b, reduceGerm X p y.val a = reduceGerm X p y.val b ->
    reduceGerm X p y.val (M a) = reduceGerm X p y.val (M b)

include hp norm in
theorem zero_cost_near
    (kill : reduceGerm X p x.val (sampleGerm X p V u x) = 0) :
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem W x.val /\ W <= V /\
        forall y : V, Membership.mem W y.val ->
          E y (sampleGerm X p V u y) = E x (sampleGerm X p V u x) := by
  refine Exists.elim (locally_rational X p V hp u x kill) fun q hq =>
    Exists.elim hq fun W hw =>
    Exists.intro W (And.intro hw.1 (And.intro hw.2.1 ?_))
  intro y hy
  rw [hw.2.2 y hy, hw.2.2 x hw.1, norm y q, norm x q]

set_option maxHeartbeats 1300000 in
include hp norm in
/-- If multiplication by f takes the unit to this analytic
section and descends at x, f is constant near x. -/
theorem descended_unit (f : V -> Complex)
    (values : forall y, E y (sampleGerm X p V u y) = f y)
    (M : (lowSections X p).stalk x.val -> (lowSections X p).stalk x.val)
    (compat : respectsReduction X p V x M)
    (unit : M (rationalGerm X p x.val 1) = sampleGerm X p V u x) :
    Exists fun q : Rat => Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem W x.val /\ W <= V /\
        forall y : V, Membership.mem W y.val -> f y = q := by
  have zero : reduceGerm X p x.val (rationalGerm X p x.val 1) = 0 :=
    (reduce_germ_zero X p hp x.val _).mpr (Exists.intro 1 rfl)
  have vanish := compat.2 (rationalGerm X p x.val 1) 0 (zero.trans (map_zero _).symm)
  erw [unit, compat.1, map_zero] at vanish
  refine Exists.elim (locally_rational X p V hp u x vanish) fun q hq =>
    Exists.elim hq fun W hw =>
    Exists.intro q (Exists.intro W (And.intro hw.1 (And.intro hw.2.1 ?_)))
  intro y hy
  rw [<- values, hw.2.2 y hy, norm y q]

include hp norm in
/-- Even independently chosen multipliers on the stalks cannot
realize a varying coordinate on a connected chart. -/
theorem no_varying_descent [PreconnectedSpace V] (f : V -> Complex)
    (values : forall y, E y (sampleGerm X p V u y) = f y)
    (varies : forall c : Complex, Exists fun y => Not (f y = c)) :
    Exists fun y : V => forall M, respectsReduction X p V y M ->
      Not (M (rationalGerm X p y.val 1) = sampleGerm X p V u y) := by
  by_contra! all
  have loc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro y
    refine Exists.elim (all y) fun M hm =>
      Exists.elim (descended_unit X p V hp u y E norm f values M hm.1 hm.2)
        fun q hq => Exists.elim hq fun W hw => ?_
    have near : IsOpen (Set.preimage (fun z : V => z.val) (W : Set (ComplexPoint X))) :=
      W.isOpen.preimage continuous_subtype_val
    exact Filter.Eventually.mono (near.mem_nhds (show Membership.mem
      (Set.preimage (fun z : V => z.val) (W : Set (ComplexPoint X))) y from hw.1))
      (fun t ht => (hw.2.2 t ht).trans (hw.2.2 y hw.1).symm)
  exact Exists.elim (varies 0) fun y _ => Exists.elim (varies (f y)) fun z hz =>
    hz (loc.apply_eq_of_preconnectedSpace z y)

end
end LegendreTensor.Hodge
