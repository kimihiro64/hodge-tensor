/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import GermRank
import LinkSpectrum

/-!
# Normalized singular links and their readings at a marked point
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

variable (A : Closeds X.left) (z : X.left) (a : linkClass X p (Min.min V U))


/-- A reading of the actual transition can be normalized to one
inside every prescribed smaller patch. -/
def chargedCenter (y : V) : Prop :=
  Membership.mem (outside X A) y.val /\
  forall W : Opens (TopCat.of (ComplexPoint X)), Membership.mem W y.val ->
    W <= outside X A -> forall le : W <= V,
    Exists fun w : OpenGroup (2*p-1) (Min.min W U) =>
      openHomologyMap (2*p-1) (show Min.min W U <= W from inf_le_left) w = 0 /\
      openHomologyMap (2*p-1) (show Min.min W U <= U from inf_le_right) w = 0 /\
      linkDual X p (Min.min V U) a
        (openHomologyMap (2*p-1) (inf_le_inf le (le_refl U)) w) = 1

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4500 in
theorem charge_at_exception (maximal : maximalQuiet X p v A z U)
    (read : readsTransition X p v hp U V a) (y : V)
    (mem : Membership.mem (exceptionSet X A U) y.val) :
    chargedCenter X p U V A a y := by
  refine And.intro mem.1 ?_
  intro W hy sub le
  refine Exists.elim (exception_charge X p v A z U maximal y.val mem W hy sub) fun d hd => ?_
  let b := openHomologyMap (2*p) (show Max.max W U <= Top.top from le_top) d
  refine Exists.elim (excise_link X p hp U V W le d b rfl) fun w hw => ?_
  let t := openHomologyMap (2*p-1) (inf_le_inf le (le_refl U)) w
  let c := rationalPeriod X p v b
  have nc : Not (c = 0) := hd
  have val : linkDual X p (Min.min V U) a t = c := read_link X p v hp U V _ read b t hw.2.2
  refine Exists.intro (HSMul.hSMul (Inv.inv c) w) (And.intro ?_ (And.intro ?_ ?_))
  next => rw [map_smul, hw.1, smul_zero]
  next => rw [map_smul, hw.2.1, smul_zero]
  next =>
    rw [map_smul, map_smul, smul_eq_mul]
    change Inv.inv c * linkDual X p (Min.min V U) a t = 1
    rw [val, mul_comm, <- div_eq_mul_inv, div_self nc]

variable {n m : Nat} (s : Fin m -> lowSample X p V)

/-- Strictly below the two-error cost for n independent labels.
The price uses the reduced width. Integrality is imposed after all
readings have been combined. -/
def linkBudget (r : Nat) (T : Matrix (Fin n) (Fin n) Real)
    (F : sampleReader X p V) (E : Fin n -> sampleReader X p V) : Prop :=
  Exists fun D : Matrix (Fin m) (Fin n) Real =>
  Exists fun G : Matrix (Fin n) (Fin n) Real =>
  Exists fun base : Nat => Exists fun b : Nat => Exists fun q : Nat => Exists fun e : Real =>
    let Z := sampleDifferences X p V s F E * D
    2 <= base /\ 1 <= q /\ 0 <= e /\ e < 1 /\
    (forall i j, Exists fun t : Int => (base : Real)^b * Z i j = t) /\
    (forall i j, Exists fun t : Int => G i j = (base : Real)^q * t) /\
    (T - (Z + G)).frobeniusSq <= e^2 * n /\
    ((b : Real) + q) * r * Real.log base <
      n * ((q * Real.log base - Real.log 2) * (1-e^2) + Real.log 2 - Real.log (1+e))

variable (x : V) {r : Nat}

set_option maxHeartbeats 1500000 in
omit [IsProjective X.hom] in
include hp in
/-- The same neighborhood rules out a saving simultaneously for all
sample sizes, all readers at those points and all error parameters. -/
theorem germ_identity_price (gen : germGenerators X p V x s r) :
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem W x.val /\ W <= V /\
      forall n : Nat, forall y : V, forall z : Fin n -> V,
        Membership.mem W y.val -> (forall i, Membership.mem W (z i).val) ->
        forall (F : sampleReader X p V) (E : Fin n -> sampleReader X p V),
          calibratedAt X p V y F -> (forall i, calibratedAt X p V (z i) (E i)) ->
          Not (linkBudget X p V s r (n := n) 1 F E) := by
  refine Exists.elim (local_germ_rank X p V hp x s gen) fun W hw =>
    Exists.intro W (And.intro hw.1 (And.intro hw.2.1 ?_))
  intro n y z hy hz F E hf he budget
  refine Exists.elim budget fun D hd => Exists.elim hd fun G hg =>
    Exists.elim hg fun base hb => Exists.elim hb fun b hq =>
    Exists.elim hq fun q h => Exists.elim h fun e test => ?_
  have width := hw.2.2 n y z hy hz F E hf he D
  have bound := Matrix.two_error_rank_log _ G test.1 test.2.1 test.2.2.2.2.1
    test.2.2.2.2.2.1 width test.2.2.1 (by rw [Fintype.card_fin]; exact test.2.2.2.2.2.2.1)
  rw [Fintype.card_fin] at bound
  exact (not_lt_of_ge bound) test.2.2.2.2.2.2.2

open scoped Classical

/-- Centered equality tests on the values of one coordinate. -/
def levelTests (f : V -> Complex) (y : V) (u : Fin n -> V) (c : Fin n -> Complex) :
    Matrix (Fin n) (Fin n) Real :=
  Matrix.of fun i j =>
    (if f (u i) = c j then 1 else 0) - (if f y = c j then 1 else 0)

/-- Require approximation only on centers carrying unit links,
and allow completely different readers for each joint test. -/
def fitsCharges (f : V -> Complex) (r n : Nat) : Prop :=
  forall y : V, forall t : Fin n -> V,
    chargedCenter X p U V A a y -> (forall i, chargedCenter X p U V A a (t i)) ->
    forall c : Fin n -> Complex, Exists fun F : sampleReader X p V =>
    Exists fun E : Fin n -> sampleReader X p V =>
      calibratedAt X p V y F /\ (forall i, calibratedAt X p V (t i) (E i)) /\
        linkBudget X p V s r (levelTests X V f y t c) F E

include hp in
/-- A coordinate admissible for the proposed chart cannot act on
the whole reduced complex by ordinary scalar multiplication. This
already fails on one degree-zero stalk, even with arbitrary readers. -/
theorem chart_unit_obstruction [PreconnectedSpace V] (O : X.left.Opens)
    (f : LocalSection X O)
    (varies : forall c : Complex, Exists fun y : V =>
      Membership.mem (cycleComponentSupport X z) y.val /\ Not (Point.evaluate O f y.val = c))
    (u : lowSample X p V)
    (E : forall y : V, (lowSections X p).stalk y.val -> Complex)
    (norm : readsRationals X p V E)
    (values : forall y : V, E y (sampleGerm X p V u y) = Point.evaluate O f y.val) :
    Exists fun y : V => forall M, respectsReduction X p V y M ->
      Not (M (rationalGerm X p y.val 1) = sampleGerm X p V u y) :=
  no_varying_descent X p V hp u E norm _ values (fun c =>
    Exists.elim (varies c) fun y hy => Exists.intro y hy.2)

end
end LegendreTensor.Hodge
