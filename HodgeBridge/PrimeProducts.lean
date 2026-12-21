/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Infinite
import PrimeProjection

/-!
# Arithmetic thresholds on the original period columns

The supports used at the different primes are unrelated. The lattice
and the class do not vary. Each detected prime divides every persistent
period, so a product of distinct primes is charged only once.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} [Fintype I] (B : Module.Basis I Rat (PeriodDomain X p))

def primeTests (v : hodgeClasses Rat X p) (S : Finset Nat) : Prop :=
  forall q, Membership.mem S q -> Nat.Prime q /\ modularDrop X p B v q

/-- Multiply the distinct primes on one fixed observer, allowing a
different exclusion and a different complete frame at every prime. -/
theorem product_observers (hp : 0 < p) (v : hodgeClasses Rat X p)
    (hv : integralPeriods X p B v.val) (S : Finset Nat) (hs : primeTests X p B v S) :
    divisibleObservers X p B (S.prod id) v.val := by
  refine Exists.elim (one_cycle_all_drops X p B hp v hv) (fun w hw => ?_)
  intro x hx lift
  refine Exists.elim (hv x hx) (fun a ha => ?_)
  have each (q : Nat) (hq : Membership.mem S q) : Nat.Prime q /\ Dvd.dvd q a.natAbs := by
    have test := hs q hq
    have h := observers_of_congruent X p B q v.val w ((hw q test.1).mp test.2) x hx lift
    refine Exists.elim h (fun b hb => And.intro test.1 (Int.natCast_dvd.mp ?_))
    rw [ha] at hb
    exact Exists.intro b (by exact_mod_cast hb)
  have combine (T : Finset Nat)
      (h : forall q, Membership.mem T q -> Nat.Prime q /\ Dvd.dvd q a.natAbs) :
      Dvd.dvd (T.prod id) a.natAbs := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T hq ih =>
      have prime := h q (Finset.mem_insert_self _ _)
      have tail := fun r hr => h r (Finset.mem_insert_of_mem hr)
      have co : Nat.Coprime q (T.prod id) := by
        apply Nat.Coprime.prod_right
        intro r hr
        apply (Nat.coprime_primes prime.1 (tail r hr).1).mpr
        intro eq
        subst r
        exact hq hr
      rw [Finset.prod_insert hq]
      exact co.mul_dvd_of_dvd_of_dvd prime.2 (ih tail)
  refine Exists.elim (Int.natCast_dvd.mpr (combine S each)) (fun b hb => Exists.intro b ?_)
  rw [ha, hb, Int.cast_mul, Int.cast_natCast]

/-- The cycle class, the support and the integral sample list are
chosen once. Every admissible product yields a period congruence and
its square divides all two-column minors on this same list. -/
theorem simultaneous_products (hp : 0 < p) (v : hodgeClasses Rat X p)
    (hv : integralPeriods X p B v.val) :
    Exists fun w : algebraicCycleClassSpan X p =>
    Exists fun Z : Closeds (productSpace X X).left =>
    Exists fun n : Nat => Exists fun C : Fin n -> ProductTest X p Z =>
      codimAtLeast (productSpace X X) p Z /\ n <= 2 * Fintype.card I /\
      integralFrame X p B Z C /\
      forall S : Finset Nat, primeTests X p B v S ->
        periodCongruent X p B (S.prod id) v.val w.val /\
        forall i j, Exists fun z : Int =>
          pairMinor X p v Z (C i) (C j) = ((S.prod id:Nat):Rat)^2 * z := by
  refine Exists.elim (one_cycle_all_moduli X p B v.val) (fun w hw => ?_)
  refine Exists.elim (exists_minimal_projection X p hp) (fun Z hz => ?_)
  refine Exists.elim (finite_integral_frame X p B Z) (fun n hn => Exists.elim hn (fun C hc => ?_))
  refine Exists.intro w (Exists.intro Z (Exists.intro n (Exists.intro C
    (And.intro hz.1 (And.intro hc.2 (And.intro hc.1 ?_))))))
  intro S hs
  have d := product_observers X p B hp v hv S hs
  exact And.intro ((hw _).mpr d) (square_minors_of_observers X p B v _ Z hz.2 C hc.1 d)

/-- The height is linear in a cleared unit observer, even though the
input conditions only involve quadratic period minors. -/
theorem product_height (hp : 0 < p) (v : hodgeClasses Rat X p)
    (hv : integralPeriods X p B v.val)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val)) :
    Exists fun D : Nat => 0 < D /\ forall S : Finset Nat,
      primeTests X p B v S -> Dvd.dvd (S.prod id) D /\ S.prod id <= D := by
  refine Exists.elim (normalized_observer X p v bad) (fun a ha => ?_)
  refine Exists.elim (B.exists_pos_zspan a) (fun D hd => ?_)
  refine Exists.intro D (And.intro hd.1 ?_)
  intro S hs
  let x := HSMul.hSMul (D:Rat) a
  have lift : liftsEverywhere X p x :=
    (persistentSubspace X p).smul_mem (D:Rat) ha.1
  refine Exists.elim (product_observers X p B hp v hv S hs x hd.2 lift) (fun z hz => ?_)
  unfold x at hz
  rw [map_smul, smul_eq_mul, ha.2, mul_one] at hz
  have div : Dvd.dvd (S.prod id) D :=
    Int.natCast_dvd_natCast.mp (Exists.intro z (by exact_mod_cast hz))
  exact And.intro div (Nat.le_of_dvd hd.1 div)

/-- At a fixed lattice, clear the rational periods only once. There
is no uniformity requirement on the geometric supports at the primes. -/
theorem algebraic_iff_products (hp : 0 < p) (v : hodgeClasses Rat X p) :
    Membership.mem (algebraicCycleClassSpan X p) v.val <->
    Exists fun D : Nat => 0 < D /\
      integralPeriods X p B (HSMul.hSMul (D:Rat) v.val) /\
      forall H : Nat, Exists fun S : Finset Nat =>
        H < S.prod id /\ primeTests X p B (HSMul.hSMul (D:Rat) v) S := by
  constructor
  next =>
    intro alg
    refine Exists.elim (clear_periods X p B v.val) (fun D hd => ?_)
    refine Exists.intro D (And.intro hd.1 (And.intro hd.2 ?_))
    intro H
    refine Exists.elim (Nat.exists_infinite_primes (H+1)) (fun q hq => ?_)
    refine Exists.intro {q} (And.intro (by simpa using Nat.lt_of_succ_le hq.1) ?_)
    intro r hr
    have eq : r = q := Finset.mem_singleton.mp hr
    subst r
    refine And.intro hq.2 (drop_of_observers X p B hp _ q ?_)
    intro x _ hx
    refine Exists.intro 0 ?_
    change rationalPeriod X p (HSMul.hSMul (D:Rat) v.val) x = _
    rw [map_smul, LinearMap.smul_apply, (algebraic_iff_lift_tests X p v.val).mp alg x hx,
      smul_zero, Int.cast_zero, mul_zero]
  next =>
    intro tests
    refine Exists.elim tests (fun D hd => ?_)
    let u : hodgeClasses Rat X p := HSMul.hSMul (D:Rat) v
    have alg : Membership.mem (algebraicCycleClassSpan X p) u.val := by
      by_contra bad
      refine Exists.elim (product_height X p B hp u hd.2.1 bad) (fun N hn => ?_)
      refine Exists.elim (hd.2.2 N) (fun S hs => ?_)
      exact (not_lt_of_ge (hn.2 S hs.2).2) hs.1
    change Membership.mem (algebraicCycleClassSpan X p) (HSMul.hSMul (D:Rat) v.val) at alg
    have h := (algebraicCycleClassSpan X p).smul_mem (Inv.inv (D:Rat)) alg
    rw [smul_smul] at h
    simpa [Nat.cast_ne_zero.mpr hd.1.ne'] using h

omit [Fintype I] in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
/-- A nonalgebraic class admits a rational basis with periods one and
zero, in which *no* prime gives a rank drop on any admissible support. -/
theorem unit_period_obstruction (hp : 0 < p) (v : hodgeClasses Rat X p)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val)) :
    Exists fun n : Nat =>
    Exists fun A : Module.Basis (Sum Unit (Fin n)) Rat (PeriodDomain X p) =>
      integralPeriods X p A v.val /\
      forall q : Nat, Nat.Prime q -> Not (modularDrop X p A v q) := by
  refine Exists.elim (normalized_observer X p v bad) (fun a ha => ?_)
  let F := rationalPeriod X p v.val
  let K := LinearMap.ker F
  let g := (LinearMap.toSpanSingleton Rat _ a).coprod K.subtype
  have raw (x : Prod Rat K) : g x = HSMul.hSMul x.1 a + x.2.val := by
    simp only [g, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, Submodule.subtype_apply]
  have coord (x : Prod Rat K) : F (g x) = x.1 := by
    rw [raw, map_add, map_smul, smul_eq_mul, show F a = 1 from ha.2,
      LinearMap.mem_ker.mp x.2.property, mul_one, add_zero]
  have bij : Function.Bijective g := by
    constructor
    next =>
      intro x y eq
      have first := (coord x).symm.trans ((congrArg F eq).trans (coord y))
      rw [raw, raw, first] at eq
      exact Prod.ext first (Subtype.ext (add_left_cancel eq))
    next =>
      intro y
      have mem : Membership.mem K (y - HSMul.hSMul (F y) a) := by
        apply LinearMap.mem_ker.mpr
        rw [map_sub, map_smul, smul_eq_mul, show F a = 1 from ha.2, mul_one, sub_self]
      refine Exists.intro (Prod.mk (F y) (Subtype.mk _ mem)) ?_
      rw [raw]
      change HSMul.hSMul (F y) a + (y - HSMul.hSMul (F y) a) = y
      rw [add_comm, sub_add_cancel]
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let U := Module.Basis.singleton Unit Rat
  let V := Module.finBasis Rat K
  let A := (U.prod V).map (LinearEquiv.ofBijective g bij)
  have head : A (Sum.inl ()) = a := by
    simp only [A, Module.Basis.map_apply, LinearEquiv.ofBijective_apply, Module.Basis.prod_apply,
      Sum.elim_inl, Function.comp_apply, raw, U, Module.Basis.singleton_apply]
    change HSMul.hSMul (1:Rat) a + (0 : K).val = a
    rw [one_smul, Submodule.coe_zero, add_zero]
  have int : integralPeriods X p A v.val := by
    intro x hx
    change Membership.mem (Submodule.span Int (Set.range A)) x at hx
    change Exists fun z : Int => F x = z
    induction hx using Submodule.span_induction with
    | mem y hy =>
      refine Exists.elim hy (fun i hi => ?_)
      rw [<- hi]
      cases i with
      | inl i =>
        cases i
        exact Exists.intro 1 (by rw [head, show F a = 1 from ha.2, Int.cast_one])
      | inr i =>
        refine Exists.intro 0 ?_
        simp only [A, Module.Basis.map_apply, LinearEquiv.ofBijective_apply, coord,
          Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, Int.cast_zero]
        rfl
    | zero => exact Exists.intro 0 ((map_zero F).trans Int.cast_zero.symm)
    | add x y _ _ hx hy =>
      refine Exists.elim hx (fun b hb => Exists.elim hy (fun c hc => ?_))
      exact Exists.intro (b+c) (by rw [map_add, hb, hc, Int.cast_add])
    | smul z y _ h =>
      refine Exists.elim h (fun b hb => Exists.intro (z*b) ?_)
      rw [<- Int.cast_smul_eq_zsmul Rat, map_smul, smul_eq_mul, hb, Int.cast_mul]
  refine Exists.intro _ (Exists.intro A (And.intro int ?_))
  intro q hq drop
  have hx : Membership.mem (periodLattice X p A) a :=
    Submodule.subset_span (Exists.intro _ head)
  refine Exists.elim (observers_of_drop X p A hp v int hq drop a hx ha.1) (fun z hz => ?_)
  rw [ha.2] at hz
  apply hq.not_dvd_one
  apply Int.natCast_dvd_natCast.mp
  refine Exists.intro z ?_
  rw [Nat.cast_one]
  exact_mod_cast hz

/-- With a fixed basis, unbounded products after a single clearing
suffice in all positive codimensions. -/
theorem hodge_iff_prime_products :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (r : Nat), 0 < r -> forall (v : hodgeClasses Rat Y r)
        (A : Module.Basis (Fin (Module.finrank Rat (PeriodDomain Y r))) Rat (PeriodDomain Y r)),
        Exists fun D : Nat => 0 < D /\
          integralPeriods Y r A (HSMul.hSMul (D:Rat) v.val) /\
          forall H : Nat, Exists fun S : Finset Nat =>
            H < S.prod id /\ primeTests Y r A (HSMul.hSMul (D:Rat) v) S := by
  constructor
  next =>
    intro alg Y _ _ _ r hr v A
    exact (algebraic_iff_products Y r A hr v).mp (alg Y r v.property)
  next =>
    intro h
    apply hodge_iff_period_saving.mpr
    intro Y _ _ _ r hr v
    have dim : Module.Finite Rat (PeriodDomain Y r) := period_homology_finite Y (2*r)
    let A := Module.finBasis Rat (PeriodDomain Y r)
    exact (algebraic_iff_period_saving Y r hr v).mp
      ((algebraic_iff_products Y r A hr v).mpr (h Y r hr v A))

/-- With universal control over the choice of lattice, one fixed prime
suffices. It is essential here that the lattice may contain a normalized
observer. The exclusions and the samples still have to be constructed. -/
theorem hodge_iff_dyadic_drop :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (r : Nat), 0 < r -> forall (v : hodgeClasses Rat Y r)
        (n : Nat) (A : Module.Basis (Sum Unit (Fin n)) Rat (PeriodDomain Y r)),
        integralPeriods Y r A v.val -> modularDrop Y r A v 2 := by
  constructor
  next =>
    intro alg Y _ _ _ r hr v n A _
    apply drop_of_observers Y r A hr v 2
    intro x _ lift
    refine Exists.intro 0 ?_
    rw [(algebraic_iff_lift_tests Y r v.val).mp (alg Y r v.property) x lift,
      Int.cast_zero, mul_zero]
  next =>
    intro h
    apply hodge_iff_prime_products.mpr
    intro Y _ _ _ r hr v A
    apply (algebraic_iff_products Y r A hr v).mp
    by_contra bad
    refine Exists.elim (unit_period_obstruction Y r hr v bad) (fun n hn => ?_)
    refine Exists.elim hn (fun B hb => ?_)
    exact hb.2 2 Nat.prime_two (h Y r hr v n B hb.1)

end
end LegendreTensor.Hodge
