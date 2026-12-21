/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import IntegralSamples
import Mathlib.Data.Nat.Prime.Basic

/-!
# From modular rank loss to a single rational cycle class

Every support can depend on the prime. The ambient lattice and the
Hodge input stay fixed. The cycle class is chosen before any prime.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- Rank at most one modulo q on one complete list of integral projections.
Divisibility means an integer multiple, even though periods are rational. -/
def modularDrop [Fintype I] (v : hodgeClasses Rat X p) (q : Nat) : Prop :=
  Exists fun Z : Closeds (productSpace X X).left =>
  Exists fun n : Nat => Exists fun C : Fin n -> ProductTest X p Z =>
    codimAtLeast (productSpace X X) p Z /\ n <= 2 * Fintype.card I /\
    integralFrame X p B Z C /\
    forall i j, Exists fun z : Int => pairMinor X p v Z (C i) (C j) = (q:Rat) * z

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1800000 in
private theorem observer_square [Fintype I] (hp : 0 < p) (v : hodgeClasses Rat X p) (q : Nat)
    (drop : modularDrop X p B v q) (x : PeriodDomain X p)
    (hx : Membership.mem (periodLattice X p B) x) (lift : liftsEverywhere X p x) :
    Exists fun z : Int => rationalPeriod X p v.val x * rationalPeriod X p v.val x =
      (q:Rat) * z := by
  refine Exists.elim drop (fun Z hz => Exists.elim hz (fun n hn => ?_))
  refine Exists.elim hn (fun C hc => ?_)
  let S := integralImage X p B Z
  let L := periodLattice X p B
  have zero : liftsEverywhere X p 0 := fun _ _ => Exists.intro 0 (map_zero _)
  have left : Membership.mem S (Prod.mk x 0) := by
    refine And.intro ?_ (And.intro hx L.zero_mem)
    refine Exists.elim (joint_observer X p hp x 0 lift zero Z hc.1) (fun a ha => ?_)
    exact Exists.intro a (Prod.ext ha.1 ha.2)
  have right : Membership.mem S (Prod.mk 0 x) := by
    refine And.intro ?_ (And.intro L.zero_mem hx)
    refine Exists.elim (joint_observer X p hp 0 x zero lift Z hc.1) (fun a ha => ?_)
    exact Exists.intro a (Prod.ext ha.1 ha.2)
  have h := all_integral_minors X p B v q Z C hc.2.2.1 hc.2.2.2 _ _ left right
  simpa only [projectedMinor, map_zero, zero_mul, sub_zero] using h

/-- A rank drop on an arbitrary support forces divisibility on each
surviving integral observer. Primality removes the square. -/
theorem observers_of_drop [Fintype I] (hp : 0 < p) (v : hodgeClasses Rat X p)
    (hv : integralPeriods X p B v.val) {q : Nat} (prime : Nat.Prime q)
    (drop : modularDrop X p B v q) : divisibleObservers X p B q v.val := by
  intro x hx lift
  refine Exists.elim (hv x hx) (fun a ha => ?_)
  refine Exists.elim (observer_square X p B hp v q drop x hx lift) (fun z hz => ?_)
  rw [ha] at hz
  have eq : a * a = (q:Int) * z := by exact_mod_cast hz
  have div : Dvd.dvd q (a.natAbs * a.natAbs) := by
    rw [<- Int.natAbs_mul]
    exact Int.natCast_dvd.mp (Exists.intro z eq)
  have one : Dvd.dvd q a.natAbs := (prime.dvd_mul.mp div).elim id id
  refine Exists.elim (Int.natCast_dvd.mpr one) (fun t ht => Exists.intro t ?_)
  rw [ha, ht, Int.cast_mul, Int.cast_natCast]

/-- A minimizing support works simultaneously for all moduli. -/
def minimalProjection (Z : Closeds (productSpace X X).left) : Prop :=
  forall x : ProductTest X p Z, liftsEverywhere X p (projectionPair X p Z x).1 /\
    liftsEverywhere X p (projectionPair X p Z x).2

theorem exists_minimal_projection (hp : 0 < p) :
    Exists fun Z : Closeds (productSpace X X).left =>
      codimAtLeast (productSpace X X) p Z /\ minimalProjection X p Z := by
  refine Exists.elim (least_joint_image X p hp) (fun Z hz => ?_)
  refine Exists.intro Z (And.intro hz.1 ?_)
  intro x
  exact (hz.2 _ _).mp (Exists.intro x (And.intro rfl rfl))

set_option maxRecDepth 3800 in
/-- At the minimizing support, each entry of each sampled column
vanishes modulo the same modulus. -/
theorem columns_of_observers (v : hodgeClasses Rat X p) (q : Nat)
    (Z : Closeds (productSpace X X).left) (hZ : minimalProjection X p Z)
    {n : Nat} (C : Fin n -> ProductTest X p Z) (hc : integralFrame X p B Z C)
    (h : divisibleObservers X p B q v.val) (i : Fin n) :
    (Exists fun a : Int => projectedBit X p v Z (C i) false = (q:Rat) * a) /\
    (Exists fun b : Int => projectedBit X p v Z (C i) true = (q:Rat) * b) := by
  have mem := integralFrame_mem X p B Z C hc i
  have eq := projected_pair X p v Z (C i)
  rw [eq.1, eq.2]
  exact And.intro (h _ mem.2.1 (hZ _).1) (h _ mem.2.2 (hZ _).2)

/-- Squared modulus on every two-column minor, with no rank-one
assumption on this particular support. -/
theorem square_minors_of_observers (v : hodgeClasses Rat X p) (q : Nat)
    (Z : Closeds (productSpace X X).left) (hZ : minimalProjection X p Z)
    {n : Nat} (C : Fin n -> ProductTest X p Z) (hc : integralFrame X p B Z C)
    (h : divisibleObservers X p B q v.val) (i j : Fin n) :
    Exists fun z : Int => pairMinor X p v Z (C i) (C j) = (q:Rat)^2 * z := by
  have hi := columns_of_observers X p B v q Z hZ C hc h i
  have hj := columns_of_observers X p B v q Z hZ C hc h j
  refine Exists.elim hi.1 (fun a ha => Exists.elim hi.2 (fun b hb => ?_))
  refine Exists.elim hj.1 (fun c hd => Exists.elim hj.2 (fun d he => ?_))
  refine Exists.intro (a*d-b*c) ?_
  rw [pairMinor, ha, hb, hd, he, Int.cast_sub, Int.cast_mul, Int.cast_mul]
  ring

theorem drop_of_observers [Fintype I] (hp : 0 < p) (v : hodgeClasses Rat X p) (q : Nat)
    (h : divisibleObservers X p B q v.val) : modularDrop X p B v q := by
  refine Exists.elim (exists_minimal_projection X p hp) (fun Z hz => ?_)
  refine Exists.elim (finite_integral_frame X p B Z) (fun n hn => Exists.elim hn (fun C hc => ?_))
  refine Exists.intro Z (Exists.intro n (Exists.intro C
    (And.intro hz.1 (And.intro hc.2 (And.intro hc.1 ?_)))))
  intro i j
  refine Exists.elim (square_minors_of_observers X p B v q Z hz.2 C hc.1 h i j)
    (fun z h => Exists.intro ((q:Int)*z) ?_)
  rw [h, Int.cast_mul, Int.cast_natCast, pow_two, mul_assoc]

/-- A single rational cycle class realizes every prime congruence
detected by a rank drop, even across different product exclusions. -/
theorem one_cycle_all_drops [Fintype I] (hp : 0 < p) (v : hodgeClasses Rat X p)
    (hv : integralPeriods X p B v.val) :
    Exists fun w : algebraicCycleClassSpan X p =>
      forall q : Nat, Nat.Prime q ->
        (modularDrop X p B v q <-> periodCongruent X p B q v.val w.val) := by
  refine Exists.elim (one_cycle_all_moduli X p B v.val) (fun w hw => Exists.intro w ?_)
  intro q hq
  rw [hw]
  exact Iff.intro (observers_of_drop X p B hp v hv hq) (drop_of_observers X p B hp v q)

end
end LegendreTensor.Hodge
