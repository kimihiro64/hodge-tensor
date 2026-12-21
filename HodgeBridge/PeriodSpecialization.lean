/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PeriodRecovery

/-!
# Specialization of cycle periods with an uncontrolled remainder

In a marked family, a closed parameter map and locally constant periods
let us specialize a whole span from a neighborhood of one fiber. The
parameter map can depend on the precision. Outside this span we keep
an arbitrary extra period per label and measure how many labels it
must distinguish. Constructing the geometric families is a separate task.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular

namespace LegendreTensor.Hodge
noncomputable section

/-- Rational homology on the entire space of complex points. -/
abbrev PeriodDomain (Y : CycleBase) (p : Nat) :=
  Homology Rat (supportPair Y Top.top).fst (2*p)

/-- A finite rational combination of actual codimension-p components.
Neither the length nor the denominators have to be constant in a family. -/
structure CycleSum (Y : CycleBase) (p : Nat) where
  length : Nat
  point : Fin length -> (Y.left : Type)
  codim : forall i, Order.coheight (point i) = p
  weight : Fin length -> Rat

variable {T : Type*} (X : T -> CycleBase)
    [forall t, IsIntegral (X t).left] [forall t, Smooth (X t).hom]
    [forall t, IsProjective (X t).hom] (b : T) (p : Nat)

/-- A marking identifies the homology to be tested in each fiber.
Only its value at the center needs to be the identity. -/
abbrev Marking :=
  forall t, LinearMap (RingHom.id Rat) (PeriodDomain (X b) p) (PeriodDomain (X t) p)

variable (tr : Marking X b p)

/-- Transport the periods of a cycle by precomposition on homology. -/
def markedPeriod (t : T) (z : CycleSum (X t) p) :
    Module.Dual Rat (PeriodDomain (X b) p) :=
  Finset.univ.sum fun i => HSMul.hSMul (z.weight i)
    ((componentPeriod (X t) p (z.point i) (z.codim i)).comp (tr t))

/-- The subspace to which nearby periods will specialize. -/
def centralPeriods (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] (q : Nat) : Submodule Rat (Module.Dual Rat (PeriodDomain Y q)) :=
  (algebraicCycleClassSpan Y q).map (periodEquiv Y (2*q)).toAddMonoidHom.toRatLinearMap

set_option maxHeartbeats 1300000 in
/-- The marking respects the original normalized component classes at the center. -/
theorem markedPeriod_at_center (htr : tr b = LinearMap.id) (t : T) (ht : t = b)
    (z : CycleSum (X t) p) :
    Membership.mem (centralPeriods (X b) p) (markedPeriod X b p tr t z) := by
  subst t
  unfold markedPeriod centralPeriods
  rw [periodMap_cycleSpan, htr]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  refine (le_sSup (a := Submodule.span Rat
    {componentPeriod (X b) p (z.point i) (z.codim i)}) ?_) ?_
  next => exact Exists.intro (z.point i) (Exists.intro (z.codim i) rfl)
  next => exact Submodule.mem_span_singleton_self _

variable {P : Type*} (pi : P -> T) (z : forall u, CycleSum (X (pi u)) p)

/-- Every summand can come from a different fiber in the chosen set. -/
def nearbyPeriods (U : Set T) : Submodule Rat (Module.Dual Rat (PeriodDomain (X b) p)) :=
  Submodule.span Rat (Set.image (fun u => markedPeriod X b p tr (pi u) (z u))
    (Set.preimage pi U))

variable [TopologicalSpace T] [TopologicalSpace P]

set_option maxHeartbeats 1200000 in
/-- One neighborhood works for the entire parameter space and for
arbitrary rational combinations. No finiteness of Betti numbers is used. -/
theorem nearbyPeriods_specialize (htr : tr b = LinearMap.id)
    (hpi : IsClosedMap pi)
    (hflat : IsLocallyConstant (fun u => markedPeriod X b p tr (pi u) (z u))) :
    Exists fun U : Set T => And (IsOpen U) (And (Membership.mem U b)
      (nearbyPeriods X b p tr pi z U <= centralPeriods (X b) p)) := by
  classical
  let good := Set.preimage (fun u => markedPeriod X b p tr (pi u) (z u))
    (centralPeriods (X b) p : Set _)
  have hopen : IsOpen good := hflat _
  let bad := Set.image pi (Compl.compl good)
  have hclosed : IsClosed bad := hpi _ hopen.isClosed_compl
  refine Exists.intro (Compl.compl bad) (And.intro hclosed.isOpen_compl (And.intro ?_ ?_))
  next =>
    intro hb
    refine Exists.elim hb (fun u hu => ?_)
    exact hu.1 (markedPeriod_at_center X b p tr htr (pi u) hu.2 (z u))
  next =>
    apply Submodule.span_le.mpr
    intro y hy
    refine Exists.elim hy (fun u hu => ?_)
    rw [<- hu.2]
    by_contra no
    exact hu.1 (Set.mem_image_of_mem pi (show Membership.mem (Compl.compl good) u from no))

/-- Per-label period identity. The residual w has no size, integrality
or support restriction. The factor one half reserves the full tolerance
for the difference of any two labels. -/
def periodEncoding {m : Nat} (x : AmbientClass (X b) (2*p))
    (g : Fin m -> Module.Dual Rat (PeriodDomain (X b) p))
    (S : Submodule Rat (Module.Dual Rat (PeriodDomain (X b) p)))
    (B d t : Nat) (w : Fin (2^t) -> Module.Dual Rat (PeriodDomain (X b) p)) : Prop :=
  forall i, Exists fun k : Fin m -> Int => Exists fun e : Fin m -> Rat =>
    And (forall l, |e l| * (B : Rat) <= 1 / 2)
      (Membership.mem S
        (HSMul.hSMul (i.val : Rat) (periodEquiv (X b) (2*p) x) -
          (Finset.univ.sum fun l =>
            HSMul.hSMul ((2 : Rat) ^ (t+d) * k l + e l) (g l)) - w i))

omit [TopologicalSpace T] in
set_option maxHeartbeats 1400000 in
/-- The same scalar observation separates the uncontrolled remainders
of all labels, including for different choices of the small errors. -/
theorem periodEncoding_injective {m : Nat} {x : AmbientClass (X b) (2*p)}
    {g : Fin m -> Module.Dual Rat (PeriodDomain (X b) p)}
    {S : Submodule Rat (Module.Dual Rat (PeriodDomain (X b) p))}
    {f : Module.Dual Rat (Module.Dual Rat (PeriodDomain (X b) p))}
    {D B d t : Nat} {a : Fin m -> Int} (ann : S <= LinearMap.ker f)
    (hD : 0 < D) (fx : f (periodEquiv (X b) (2*p) x) = (D : Rat))
    (fg : forall l, f (g l) = (a l : Rat))
    (cost : Finset.univ.sum (fun l => |a l|) < (B : Int)) (gap : D < 2 ^ d)
    {w : Fin (2^t) -> Module.Dual Rat (PeriodDomain (X b) p)}
    (enc : periodEncoding X b p x g S B d t w) :
    Function.Injective (fun i => f (w i)) := by
  intro i j heq
  change f (w i) = f (w j) at heq
  refine Exists.elim (enc i) (fun k hk => ?_)
  refine Exists.elim hk (fun e he => ?_)
  refine Exists.elim (enc j) (fun l hl => ?_)
  refine Exists.elim hl (fun u hu => ?_)
  refine Submodule.LabelMatch.eq (le_refl (LinearMap.ker f)) hD fx fg cost gap ?_
  refine Exists.intro (fun s => k s - l s) (Exists.intro (fun s => e s - u s)
    (And.intro ?_ ?_))
  next =>
    intro s
    calc
      _ <= (|e s| + |u s|) * (B : Rat) :=
        mul_le_mul_of_nonneg_right (abs_sub _ _) (Nat.cast_nonneg _)
      _ <= 1 / 2 + 1 / 2 := by rw [add_mul]; exact add_le_add (he.1 s) (hu.1 s)
      _ = 1 := by norm_num
  next =>
    have h := ann (S.sub_mem he.2 hu.2)
    rw [sub_sub_sub_comm] at h
    have hw : Membership.mem (LinearMap.ker f) (w i - w j) :=
      LinearMap.mem_ker.mpr (by rw [map_sub, heq, sub_self])
    have hp := (LinearMap.ker f).add_mem h hw
    rw [sub_add_cancel, sub_sub_sub_comm] at hp
    simp only [Int.cast_sub, Int.cast_natCast, sub_smul, mul_sub,
      sub_add_sub_comm, Finset.sum_sub_distrib]
    exact hp

omit [TopologicalSpace T] in
set_option maxHeartbeats 1600000 in
/-- A stronger dyadic budget forces a linear lower bound on each
remaining scalar, even with arbitrary denominators in that remainder. -/
theorem periodEncoding_mass {m : Nat} {x : AmbientClass (X b) (2*p)}
    {g : Fin m -> Module.Dual Rat (PeriodDomain (X b) p)}
    {S : Submodule Rat (Module.Dual Rat (PeriodDomain (X b) p))}
    {f : Module.Dual Rat (Module.Dual Rat (PeriodDomain (X b) p))}
    {D B d t : Nat} {a : Fin m -> Int} (ann : S <= LinearMap.ker f)
    (fx : f (periodEquiv (X b) (2*p) x) = (D : Rat))
    (fg : forall l, f (g l) = (a l : Rat))
    (cost : Finset.univ.sum (fun l => |a l|) < (B : Int)) (gap : D + D <= 2 ^ d)
    {w : Fin (2^t) -> Module.Dual Rat (PeriodDomain (X b) p)}
    (enc : periodEncoding X b p x g S B d t w) (i : Fin (2^t)) :
    (i.val : Rat) * D < |f (w i)| + 1 / 2 := by
  refine Exists.elim (enc i) (fun k hk => ?_)
  refine Exists.elim hk (fun e he => ?_)
  let Z := Finset.univ.sum fun l => k l * a l
  let E := Finset.univ.sum fun l => e l * (a l : Rat)
  have eq := LinearMap.mem_ker.mp (ann he.2)
  simp only [map_sub, map_smul, map_sum, smul_eq_mul, fg, fx, add_mul,
    Finset.sum_add_distrib] at eq
  have ht : (i.val : Rat) * D - (2 : Rat)^(t+d) * Z = f (w i) + E := by
    dsimp only [Z, E]
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum, <- mul_assoc]
    rw [<- sub_eq_zero.mp eq, <- sub_sub, sub_add_cancel]
  have small : |E| * B < 1 / 2 * (B : Rat) := by
    calc
      _ <= (Finset.univ.sum fun l => |e l * (a l : Rat)|) * B :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
      _ <= 1 / 2 * Finset.univ.sum (fun l => |(a l : Rat)|) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (he.1 l) (abs_nonneg _)
      _ < _ := mul_lt_mul_of_pos_left (by exact_mod_cast cost) (by norm_num)
  have half : |E| < 1 / 2 := lt_of_mul_lt_mul_right small (Nat.cast_nonneg _)
  have far : (i.val : Rat) * D <= |(i.val : Rat) * D - (2 : Rat)^(t+d) * Z| := by
    have bound : i.val * D + i.val * D <= 2 ^ (t+d) := by
      rw [<- Nat.mul_add, pow_add]
      exact Nat.mul_le_mul i.isLt.le gap
    have base : (i.val : Rat) * D + i.val * D <= (2 : Rat)^(t+d) := by
      exact_mod_cast bound
    by_cases neg : Z <= 0
    next =>
      refine le_trans ?_ (le_abs_self _)
      exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast neg)))
    next =>
      have one : (1 : Rat) <= Z := by exact_mod_cast (show (1 : Int) <= Z by omega)
      have high := base.trans (le_mul_of_one_le_right (by positivity) one)
      rw [abs_sub_comm]
      exact le_trans (le_sub_iff_add_le.mpr high) (le_abs_self _)
  rw [ht] at far
  exact lt_of_le_of_lt (far.trans (abs_add_le _ _)) (add_lt_add_right half _)

set_option maxHeartbeats 1400000 in
/-- Under failure of algebraicity, choose a single integral signature
before the parameter spaces, neighborhoods, error budgets and labels.
For every closed parameter map some neighborhood forces every valid
code to retain all label information in its uncontrolled part. -/
theorem uniform_period_escape
    (x : AmbientClass (X b) (2*p))
    (hx : Not (Membership.mem (algebraicCycleClassSpan (X b) p) x))
    {m : Nat} (g : Fin m -> Module.Dual Rat (PeriodDomain (X b) p))
    (htr : tr b = LinearMap.id) :
    Exists fun f : Module.Dual Rat (Module.Dual Rat (PeriodDomain (X b) p)) =>
    Exists fun D : Nat => Exists fun a : Fin m -> Int =>
      And (0 < D) (And (f (periodEquiv (X b) (2*p) x) = (D : Rat))
        (And (forall l, f (g l) = (a l : Rat))
          (And (centralPeriods (X b) p <= LinearMap.ker f)
          (forall (Q : Type*) [TopologicalSpace Q] (r : Q -> T)
            (y : forall u, CycleSum (X (r u)) p), IsClosedMap r ->
            IsLocallyConstant (fun u => markedPeriod X b p tr (r u) (y u)) ->
            Exists fun U : Set T => And (IsOpen U) (And (Membership.mem U b)
              (forall (B d t : Nat) (w : Fin (2^t) -> Module.Dual Rat (PeriodDomain (X b) p)),
                Finset.univ.sum (fun l => |a l|) < (B : Int) -> D < 2 ^ d ->
                periodEncoding X b p x g (nearbyPeriods X b p tr r y U) B d t w ->
                And (Function.Injective (fun i => f (w i)))
                  (D + D <= 2 ^ d -> forall i : Fin (2^t),
                    (i.val : Rat) * D < |f (w i)| + 1 / 2))))))) := by
  let L := (periodEquiv (X b) (2*p)).toAddMonoidHom.toRatLinearMap
  have hi : Function.Injective L := (periodEquiv (X b) (2*p)).injective
  have miss : Not (Membership.mem (centralPeriods (X b) p) (periodEquiv (X b) (2*p) x)) := by
    intro h
    apply hx
    rw [<- Submodule.comap_map_eq_of_injective hi (algebraicCycleClassSpan (X b) p)]
    exact Submodule.mem_comap.mpr h
  refine Exists.elim (Submodule.exists_integral_observer miss g) (fun f hf => ?_)
  refine Exists.elim hf (fun D hD => ?_)
  refine Exists.elim hD (fun a ha => ?_)
  refine Exists.intro f (Exists.intro D (Exists.intro a
    (And.intro ha.2.1 (And.intro ha.2.2.1 (And.intro ha.2.2.2 (And.intro ha.1 ?_))))))
  intro Q _ r y hr hy
  refine Exists.elim (nearbyPeriods_specialize X b p tr r y htr hr hy) (fun U hU => ?_)
  refine Exists.intro U (And.intro hU.1 (And.intro hU.2.1 ?_))
  intro B d t w cost gap enc
  have ann := le_trans hU.2.2 ha.1
  exact And.intro (periodEncoding_injective X b p ann ha.2.1 ha.2.2.1 ha.2.2.2 cost gap enc)
    (fun high => periodEncoding_mass X b p ann ha.2.2.1 ha.2.2.2 cost high enc)

set_option maxHeartbeats 1700000 in
/-- Suffices to save on the observed remainder, either by coding all
its values in a smaller alphabet or by paying at most half the observed
target size at one positive label. The parameter space may depend on
the observer and both budgets. Choose it before the neighborhood. -/
theorem algebraic_of_remainder_saving
    (x : AmbientClass (X b) (2*p))
    {m : Nat} (g : Fin m -> Module.Dual Rat (PeriodDomain (X b) p))
    (htr : tr b = LinearMap.id)
    (short : forall f : Module.Dual Rat (Module.Dual Rat (PeriodDomain (X b) p)),
      Not (f (periodEquiv (X b) (2*p) x) = 0) ->
      forall B d : Nat, Exists fun Q : TopCat =>
      Exists fun r : Q -> T => Exists fun y : forall u, CycleSum (X (r u)) p =>
        And (IsClosedMap r)
        (And (IsLocallyConstant (fun u => markedPeriod X b p tr (r u) (y u)))
          (forall U : Set T, IsOpen U -> Membership.mem U b ->
            Exists fun t : Nat =>
            Exists fun w : Fin (2^t) -> Module.Dual Rat (PeriodDomain (X b) p) =>
            And (periodEncoding X b p x g (nearbyPeriods X b p tr r y U) B d t w)
              (Or (Exists fun i : Fin (2^t) => And (0 < i.val)
                (2 * |f (w i)| <= (i.val : Rat) * |f (periodEquiv (X b) (2*p) x)|))
              (Exists fun s : Nat => Exists fun q : Nat =>
                Exists fun code : Fin (2^t) -> Fin s -> Fin q =>
                Exists fun read : (Fin s -> Fin q) -> Rat =>
                  And (q^s < 2^t) (forall i, read (code i) = f (w i))))))) :
    Membership.mem (algebraicCycleClassSpan (X b) p) x := by
  by_contra miss
  refine Exists.elim (uniform_period_escape X b p tr x miss g htr) (fun f hf => ?_)
  refine Exists.elim hf (fun D hD => ?_)
  refine Exists.elim hD (fun a ha => ?_)
  have nz : Not (f (periodEquiv (X b) (2*p) x) = 0) := by
    rw [ha.2.1]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha.1)
  let M := Finset.univ.sum (fun l => |a l|)
  let B := M.natAbs + 1
  have cost : M < (B : Int) := by unfold B; omega
  refine Exists.elim (short f nz B (D+1)) (fun Q hQ => ?_)
  refine Exists.elim hQ (fun r hr => ?_)
  refine Exists.elim hr (fun y hy => ?_)
  refine Exists.elim (ha.2.2.2.2 Q r y hy.1 hy.2.1) (fun U hU => ?_)
  refine Exists.elim (hy.2.2 U hU.1 hU.2.1) (fun t ht => ?_)
  refine Exists.elim ht (fun w hw => ?_)
  have high : D + D <= 2 ^ (D+1) := by
    rw [pow_succ]
    have hd : D < 2 ^ D := Nat.lt_two_pow_self
    omega
  have obs := hU.2.2 B (D+1) t w cost (lt_of_lt_of_le (Nat.lt_add_of_pos_right ha.1) high) hw.1
  refine Or.elim hw.2 (fun low => ?_) (fun small => ?_)
  next =>
    refine Exists.elim low (fun i hi => ?_)
    have li := obs.2 high i
    have ub := hi.2
    rw [ha.2.1, abs_of_nonneg (Nat.cast_nonneg D : (0 : Rat) <= D)] at ub
    have one : (1 : Rat) <= (i.val : Rat) * D := by
      exact_mod_cast (show 1 <= i.val * D from Nat.mul_pos hi.1 ha.1)
    linarith
  refine Exists.elim small (fun s hs => ?_)
  refine Exists.elim hs (fun q hq => ?_)
  refine Exists.elim hq (fun code hc => ?_)
  refine Exists.elim hc (fun read hread => ?_)
  have hi : Function.Injective code := by
    intro i j e
    apply obs.1
    exact (hread.2 i).symm.trans ((congrArg read e).trans (hread.2 j))
  have size := Fintype.card_le_of_injective code hi
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at size
  exact (not_lt_of_ge size) hread.1

end
end LegendreTensor.Hodge
