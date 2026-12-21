/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.NumberTheory.NumberField.RankHeight
import PeriodSpecialization

/-!
# Specialization and scalar comparison over arbitrary number fields

The finite place term uses a single global algebraic integer. Local
readouts of nearby periods may vary between infinite places. Exact
detection by one marked cycle is necessary and sufficient for this
scalar comparison. Existence for general Hodge classes remains open.
-/

set_option autoImplicit false

open NumberField CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace LegendreTensor.Hodge
noncomputable section

variable {T : Type*} (X : T -> CycleBase)
    [forall t, IsIntegral (X t).left] [forall t, Smooth (X t).hom]
    [forall t, IsProjective (X t).hom] (b : T) (p : Nat)
    (tr : Marking X b p) {P : Type*} (pi : P -> T)
    (z : forall u, CycleSum (X (pi u)) p)
    (f : Module.Dual Rat (Module.Dual Rat (PeriodDomain (X b) p)))

/-- One global integral correction and independently scaled local
measurements of the same observer on the available periods. -/
def placeSaving (U : Set T) (K : Type*) [Field K] [NumberField K] (a M : Nat) : Prop :=
  Exists fun h : RingOfIntegers K =>
  Exists fun y : InfinitePlace K -> Module.Dual Rat (PeriodDomain (X b) p) =>
  Exists fun c : InfinitePlace K -> Complex =>
    And (forall v, Membership.mem (nearbyPeriods X b p tr pi z U) (y v))
      ((Finset.univ.sum fun v : InfinitePlace K =>
        (v.mult : Real) * Norm.norm
          (v.embedding ((a : K) - M * (h : K)) - c v * (f (y v) : Complex))) <
        (Module.finrank Rat K : Real) * a)

set_option maxHeartbeats 1000000 in
/-- Neither independent complex scalars nor a larger number field
can substitute for an actual cycle detected by this observer. -/
theorem placeSaving_iff (U : Set T) (K : Type*) [Field K] [NumberField K]
    {a M : Nat} (pos : 0 < a) (gap : a + a <= M) :
    placeSaving X b p tr pi z f U K a M <->
      Exists fun u => And (Membership.mem U (pi u))
        (Not (f (markedPeriod X b p tr (pi u) (z u)) = 0)) := by
  constructor
  next =>
    intro saving
    by_contra miss
    have ann : nearbyPeriods X b p tr pi z U <= LinearMap.ker f := by
      apply Submodule.span_le.mpr
      intro v hv
      refine Exists.elim hv (fun u hu => ?_)
      apply LinearMap.mem_ker.mpr
      rw [<- hu.2]
      by_contra nz
      exact miss (Exists.intro u (And.intro hu.1 nz))
    refine Exists.elim saving (fun h hh => ?_)
    refine Exists.elim hh (fun y hy => ?_)
    refine Exists.elim hy (fun c hc => ?_)
    apply (not_lt_of_ge (target_le_sum_place_budgets gap h
      (fun v => v ((a : K) - M * (h : K))) (fun _ => le_rfl)))
    have zero (v) : f (y v) = 0 := LinearMap.mem_ker.mp (ann (hc.1 v))
    simpa only [zero, Rat.cast_zero, mul_zero, sub_zero, InfinitePlace.norm_embedding_eq]
      using hc.2
  next =>
    intro hit
    refine Exists.elim hit (fun u hu => ?_)
    let y := markedPeriod X b p tr (pi u) (z u)
    have mem : Membership.mem (nearbyPeriods X b p tr pi z U) y :=
      Submodule.subset_span (Set.mem_image_of_mem _
        (show Membership.mem (Set.preimage pi U) u from hu.1))
    have nz : Not ((f y : Complex) = 0) := Rat.cast_ne_zero.mpr hu.2
    refine Exists.intro 0 (Exists.intro (fun _ => y) (Exists.intro
      (fun _ => (a : Complex) / (f y : Complex)) (And.intro (fun _ => mem) ?_)))
    have zK : ((0 : RingOfIntegers K) : K) = 0 := map_zero (algebraMap (RingOfIntegers K) K)
    simp only [zK, mul_zero, sub_zero, map_natCast, div_mul_cancel_of_imp (fun h => (nz h).elim),
      sub_self, norm_zero, Finset.sum_const_zero]
    exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (Nat.cast_pos.mpr pos)

variable [TopologicalSpace T] [TopologicalSpace P]

/-- It is enough for the zero set of one observable to be open.
The designated test set W can exclude the center. -/
theorem central_detection_of_placeSaving (W : Set T)
    (closed : IsClosedMap pi)
    (zeroOpen : IsOpen {u | f (markedPeriod X b p tr (pi u) (z u)) = 0})
    (freq : forall U : Set T, IsOpen U -> Membership.mem U b ->
      Exists fun K : Type* => Exists fun _ : Field K => Exists fun _ : NumberField K =>
      Exists fun a : Nat => Exists fun M : Nat =>
        And (0 < a) (And (a + a <= M) (placeSaving X b p tr pi z f (Min.min U W) K a M))) :
    Exists fun u => And (pi u = b) (Not (f (markedPeriod X b p tr (pi u) (z u)) = 0)) := by
  let Z := {u | f (markedPeriod X b p tr (pi u) (z u)) = 0}
  let bad := Set.image pi (Compl.compl Z)
  have cb : IsClosed bad := closed _ zeroOpen.isClosed_compl
  by_contra miss
  have outside : Membership.mem (Compl.compl bad) b := by
    intro h
    refine Exists.elim h (fun u hu => ?_)
    exact miss (Exists.intro u (And.intro hu.2 hu.1))
  refine Exists.elim (freq _ cb.isOpen_compl outside) (fun K hK => ?_)
  refine Exists.elim hK (fun fld hf => ?_)
  refine Exists.elim hf (fun num hn => ?_)
  refine Exists.elim hn (fun a ha => ?_)
  refine Exists.elim ha (fun M hM => ?_)
  refine Exists.elim ((placeSaving_iff X b p tr pi z f _ K hM.1 hM.2.1).mp hM.2.2)
    (fun u hu => ?_)
  exact hu.1.1 (Set.mem_image_of_mem pi (show Membership.mem (Compl.compl Z) u from hu.2))

omit [TopologicalSpace P] in
set_option maxHeartbeats 1600000 in
/-- The coefficient field, modulus and label may change with the
neighborhood. Only the closed parameter map and openness of the zero
set for the chosen observer must persist. No bound on the dimensions
of the ambient rational cohomology spaces is assumed. -/
theorem algebraic_of_nearby_placeSavings (W : Set T)
    (x : AmbientClass (X b) (2*p)) (htr : tr b = LinearMap.id)
    (gain : forall l : Module.Dual Rat (Module.Dual Rat (PeriodDomain (X b) p)),
      l (periodEquiv (X b) (2*p) x) = 1 ->
      Exists fun Q : TopCat => Exists fun r : Q -> T =>
      Exists fun y : forall u, CycleSum (X (r u)) p =>
        And (IsClosedMap r)
          (And (IsOpen {u | l (markedPeriod X b p tr (r u) (y u)) = 0})
            (forall U : Set T, IsOpen U -> Membership.mem U b ->
              Exists fun K : Type* => Exists fun _ : Field K => Exists fun _ : NumberField K =>
              Exists fun a : Nat => Exists fun M : Nat =>
                And (0 < a) (And (a + a <= M)
                  (placeSaving X b p tr r y l (Min.min U W) K a M))))) :
    Membership.mem (algebraicCycleClassSpan (X b) p) x := by
  let L := (periodEquiv (X b) (2*p)).toAddMonoidHom.toRatLinearMap
  have hi : Function.Injective L := (periodEquiv (X b) (2*p)).injective
  rw [<- Submodule.comap_map_eq_of_injective hi (algebraicCycleClassSpan (X b) p)]
  apply Submodule.mem_comap.mpr
  change Membership.mem (centralPeriods (X b) p) (L x)
  by_contra miss
  refine Exists.elim (Submodule.exists_le_ker_of_notMem miss) (fun g hg => ?_)
  let l := HSMul.hSMul (1 / g (L x)) g
  have one : l (periodEquiv (X b) (2*p) x) = 1 := by
    change 1 / g (L x) * g (L x) = 1
    exact div_mul_cancel_of_imp (fun e => (hg.1 e).elim)
  refine Exists.elim (gain l one) (fun Q hQ => ?_)
  refine Exists.elim hQ (fun r hr => ?_)
  refine Exists.elim hr (fun y hy => ?_)
  refine Exists.elim (central_detection_of_placeSaving X b p tr r y l W hy.1
    hy.2.1 hy.2.2) (fun u hu => ?_)
  have zero := LinearMap.mem_ker.mp (hg.2 (markedPeriod_at_center X b p tr htr (r u) hu.1 (y u)))
  apply hu.2
  change 1 / g (L x) * g (markedPeriod X b p tr (r u) (y u)) = 0
  rw [zero, mul_zero]

end
end LegendreTensor.Hodge
