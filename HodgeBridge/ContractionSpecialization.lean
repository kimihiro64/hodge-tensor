/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import AdelicSpecialization
import Mathlib.Topology.Instances.RatLemmas
import UniformContraction

/-!
# A common neighborhood for the contraction tests

Only the zeros shared by the entire central fiber need to persist
locally along that fiber. Finite-dimensional homology reduces this
to a finite intersection before projecting off the parameter space.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular NumberField Module
namespace LegendreTensor.Hodge
noncomputable section

variable {T P : Type*} (X : T -> CycleBase)
    [forall t, IsIntegral (X t).left] [forall t, Smooth (X t).hom]
    [forall t, IsProjective (X t).hom] (b : T) (p : Nat)
    (tr : Marking X b p) (pi : P -> T) (z : forall u, CycleSum (X (pi u)) p)

/-- The marked period as a function on the cycle parameter space. -/
abbrev fiberMark (u : P) := markedPeriod X b p tr (pi u) (z u)

variable [TopologicalSpace P]

/-- Each common zero on the central fiber remains zero locally at
each point of the fiber. Its neighborhood may depend on the zero. -/
def persistentZeros : Prop :=
  forall x : PeriodDomain (X b) p, (forall u, pi u = b -> fiberMark X b p tr pi z u x = 0) ->
    forall u, pi u = b -> Membership.mem (interior {v | fiberMark X b p tr pi z v x = 0}) u

theorem persistentZeros_of_open (op : forall x, IsOpen {u | fiberMark X b p tr pi z u x = 0}) :
    persistentZeros X b p tr pi z := by
  intro x all u hu
  rw [(op x).interior_eq]
  exact all u hu

variable [TopologicalSpace T]

set_option maxHeartbeats 1400000 in
/-- One neighborhood works for every linear test, including when
the fiber is empty or its periods already span the whole dual. -/
theorem simultaneous_span (closed : IsClosedMap pi) (zeros : persistentZeros X b p tr pi z) :
    Exists fun U : Set T => IsOpen U /\ Membership.mem U b /\
      nearbyPeriods X b p tr pi z U = nearbyPeriods X b p tr pi z {b} := by
  have dim : Module.Finite Rat (PeriodDomain (X b) p) :=
    period_homology_finite (X b) (2*p)
  let f := fiberMark X b p tr pi z
  let S := Submodule.span Rat (Set.image f (Set.preimage pi {b}))
  let Z := S.dualCoannihilator
  let basis := Module.finBasis Rat Z
  let O := fun i => interior {v | f v (basis i).val = 0}
  let good := Set.iInter O
  have op : IsOpen good := isOpen_iInter_of_finite (fun _ => isOpen_interior)
  have fiber (u : P) (hu : pi u = b) : Membership.mem good u := by
    apply Set.mem_iInter.mpr
    intro i
    refine zeros (basis i).val ?_ u hu
    intro v hv
    exact (Submodule.mem_dualCoannihilator _).mp (basis i).property (f v)
      (Submodule.subset_span (Set.mem_image_of_mem f (show
        Membership.mem (Set.preimage pi {b}) v from hv)))
  let bad := Set.image pi (Compl.compl good)
  let U := Compl.compl bad
  have center : Membership.mem U b := by
    intro h
    refine Exists.elim h (fun u hu => ?_)
    exact hu.1 (fiber u hu.2)
  refine Exists.intro U (And.intro (closed _ op.isClosed_compl).isOpen_compl
    (And.intro center (le_antisymm ?_ ?_)))
  next =>
    apply Submodule.span_le.mpr
    intro t ht
    refine Exists.elim ht (fun u hu => ?_)
    have inside : Membership.mem good u := by
      by_contra no
      exact hu.1 (Set.mem_image_of_mem pi (show Membership.mem (Compl.compl good) u from no))
    have zero : (f u).domRestrict Z = 0 := by
      apply basis.ext
      intro i
      have val : Membership.mem {v | f v (basis i).val = 0} u :=
        interior_subset (Set.mem_iInter.mp inside i)
      exact val
    have eq : S.dualCoannihilator.dualAnnihilator = S :=
      Subspace.dualCoannihilator_dualAnnihilator_eq
    rw [<- hu.2]
    change Membership.mem S (f u)
    rw [<- eq, Submodule.mem_dualAnnihilator]
    intro x hx
    exact DFunLike.congr_fun zero (Subtype.mk x hx)
  next =>
    exact Submodule.span_mono (Set.image_mono (Set.preimage_mono
      (Set.singleton_subset_iff.mpr center)))

/-- Every adelic comparison of the marked span has exactly the same
answer on this neighborhood and on the central fiber. -/
theorem simultaneous_savings (closed : IsClosedMap pi)
    (zeros : persistentZeros X b p tr pi z) :
    Exists fun U : Set T => IsOpen U /\ Membership.mem U b /\
      forall (l : Dual Rat (Dual Rat (PeriodDomain (X b) p))) (K : Type*) [Field K]
        [NumberField K] (a M : Nat),
        placeSaving X b p tr pi z l U K a M <->
          placeSaving X b p tr pi z l {b} K a M := by
  refine Exists.elim (simultaneous_span X b p tr pi z closed zeros) (fun U hu => ?_)
  refine Exists.intro U (And.intro hu.1 (And.intro hu.2.1 ?_))
  intro l K _ _ a M
  unfold placeSaving
  rw [hu.2.2]

/-- All rational Hodge periods at the chosen center. -/
abbrev testedPeriods (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] (q : Nat) : Submodule Rat (Dual Rat (PeriodDomain Y q)) :=
  (hodgeClasses Rat Y q).map (periodEquiv Y (2*q)).toAddMonoidHom.toRatLinearMap

/-- In each neighborhood choose a tensor comparison with proposed
period space D. Every homology class detected by D must admit an
adelic saving there. The field and modulus may depend on the class. -/
def nearbyComparison : Prop :=
  forall U : Set T, IsOpen U -> Membership.mem U b ->
    Exists fun D : Submodule Rat (Dual Rat (PeriodDomain (X b) p)) =>
      uniformRecovery (testedPeriods (X b) p) D LinearMap.id /\
      forall x : PeriodDomain (X b) p, (Exists fun d : D => Not (d.val x = 0)) ->
        Exists fun K : Type => Exists fun fld : Field K => Exists fun num : NumberField K =>
        Exists fun a : Nat => Exists fun M : Nat =>
          letI := fld
          letI := num
          0 < a /\ a + a <= M /\
            placeSaving X b p tr pi z (Dual.eval Rat _ x) U K a M

set_option maxHeartbeats 1200000 in
/-- With the family fixed, comparisons in every neighborhood force
the period span of this very parameter fiber to cover the test space. -/
theorem nearbyComparison_le (closed : IsClosedMap pi) (zeros : persistentZeros X b p tr pi z)
    (gain : nearbyComparison X b p tr pi z) :
    testedPeriods (X b) p <= nearbyPeriods X b p tr pi z {b} := by
  have dim : Module.Finite Rat (PeriodDomain (X b) p) :=
    period_homology_finite (X b) (2*p)
  refine Exists.elim (simultaneous_savings X b p tr pi z closed zeros) (fun U hu => ?_)
  refine Exists.elim (gain U hu.1 hu.2.1) (fun D hd => ?_)
  refine le_trans (uniformRecovery_le _ _ _ hd.1) ?_
  let S := nearbyPeriods X b p tr pi z {b}
  have eq : S.dualCoannihilator.dualAnnihilator = S :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  intro v hv
  change Membership.mem S v
  rw [<- eq, Submodule.mem_dualAnnihilator]
  intro x hx
  by_contra ne
  refine Exists.elim (hd.2 x (Exists.intro (Subtype.mk v hv) ne)) (fun K hf => ?_)
  refine Exists.elim hf (fun fld hn => ?_)
  refine Exists.elim hn (fun num ha => ?_)
  refine Exists.elim ha (fun a hm => ?_)
  refine Exists.elim hm (fun M test => ?_)
  let l := Dual.eval Rat (PeriodDomain (X b) p) x
  have down := (hu.2.2 l K a M).mp test.2.2
  refine Exists.elim ((placeSaving_iff X b p tr pi z l {b} K test.1 test.2.1).mp down)
    (fun u h => ?_)
  apply h.2
  exact (Submodule.mem_dualCoannihilator _).mp hx (fiberMark X b p tr pi z u)
    (Submodule.subset_span (Set.mem_image_of_mem _ (show
      Membership.mem (Set.preimage pi {b}) u from h.1)))

omit [TopologicalSpace P] in
set_option maxHeartbeats 1200000 in
/-- If the fiber supplies the required span, the same comparison
and rational field work in all neighborhoods. -/
theorem nearbyComparison_of_le (span : testedPeriods (X b) p <= nearbyPeriods X b p tr pi z {b}) :
    nearbyComparison X b p tr pi z := by
  have dim : Module.Finite Rat (PeriodDomain (X b) p) :=
    period_homology_finite (X b) (2*p)
  let H := testedPeriods (X b) p
  intro U _ center
  refine Exists.intro H (And.intro ((uniformRecovery_iff H H LinearMap.id
    (fun _ _ h => h)).mpr le_rfl) ?_)
  intro x det
  let l := Dual.eval Rat (PeriodDomain (X b) p) x
  refine Exists.intro Rat (Exists.intro inferInstance (Exists.intro inferInstance
    (Exists.intro 1 (Exists.intro 2 (And.intro (by decide) (And.intro (by decide) ?_))))))
  refine (placeSaving_iff X b p tr pi z l U Rat (by decide : 0 < 1)
    (by decide : 1 + 1 <= 2)).mpr ?_
  by_contra no
  have kill : nearbyPeriods X b p tr pi z {b} <= LinearMap.ker l := by
    apply Submodule.span_le.mpr
    intro v hv
    refine Exists.elim hv (fun u hu => ?_)
    rw [<- hu.2]
    have eq : pi u = b := hu.1
    apply LinearMap.mem_ker.mpr
    by_contra nz
    exact no (Exists.intro u (And.intro (show Membership.mem U (pi u) by rwa [eq]) nz))
  refine Exists.elim det (fun d hd => ?_)
  exact hd (LinearMap.mem_ker.mp (kill (span d.property)))

/-- The exact test for this parameter family. -/
theorem nearbyComparison_iff (closed : IsClosedMap pi)
    (zeros : persistentZeros X b p tr pi z) :
    nearbyComparison X b p tr pi z <->
      testedPeriods (X b) p <= nearbyPeriods X b p tr pi z {b} :=
  Iff.intro (nearbyComparison_le X b p tr pi z closed zeros)
    (nearbyComparison_of_le X b p tr pi z)

set_option maxHeartbeats 1200000 in
/-- The normalized periods in the central fiber come from the actual
algebraic span, by the identity marking at b. -/
theorem hodgeSpace_of_nearbyComparison (htr : tr b = LinearMap.id)
    (closed : IsClosedMap pi) (zeros : persistentZeros X b p tr pi z)
    (gain : nearbyComparison X b p tr pi z) :
    hodgeClasses Rat (X b) p <= algebraicCycleClassSpan (X b) p := by
  let L := (periodEquiv (X b) (2*p)).toAddMonoidHom.toRatLinearMap
  have inj : Function.Injective L := (periodEquiv (X b) (2*p)).injective
  apply (Submodule.map_le_map_iff_of_injective inj _ _).mp
  refine le_trans ((nearbyComparison_iff X b p tr pi z closed zeros).mp gain) ?_
  apply Submodule.span_le.mpr
  intro v hv
  refine Exists.elim hv (fun u hu => ?_)
  rw [<- hu.2]
  exact markedPeriod_at_center X b p tr htr (pi u) hu.1 (z u)

omit [TopologicalSpace T] in
/-- Continuous real evaluations of the rational periods have open
zero sets on a locally connected parameter space. -/
theorem persistentZeros_of_continuous [LocallyConnectedSpace P]
    (period : forall x, Continuous (fun u => (fiberMark X b p tr pi z u x : Real))) :
    persistentZeros X b p tr pi z := by
  apply persistentZeros_of_open
  intro x
  let f := fun u => fiberMark X b p tr pi z u x
  have cont : Continuous f := Rat.isEmbedding_coe_real.continuous_iff.mpr (period x)
  apply isOpen_iff_forall_mem_open.mpr
  intro u hu
  refine Exists.intro (connectedComponent u) (And.intro ?_ (And.intro
    isOpen_connectedComponent mem_connectedComponent))
  intro v hv
  have sub := ((isPreconnected_connectedComponent (x := u)).image f cont.continuousOn).subsingleton
  have eq : f v = f u := sub (Set.mem_image_of_mem f hv)
    (Set.mem_image_of_mem f mem_connectedComponent)
  exact eq.trans hu

/-- In the compact case continuity of the projection gives the
closed-map hypothesis. Continuity of the evaluations suffices for
the simultaneous comparison. -/
theorem hodgeSpace_of_compactComparison [T2Space T] [CompactSpace P] [LocallyConnectedSpace P]
    (htr : tr b = LinearMap.id) (proj : Continuous pi)
    (period : forall x, Continuous (fun u => (fiberMark X b p tr pi z u x : Real)))
    (gain : nearbyComparison X b p tr pi z) :
    hodgeClasses Rat (X b) p <= algebraicCycleClassSpan (X b) p :=
  hodgeSpace_of_nearbyComparison X b p tr pi z htr proj.isClosedMap
    (persistentZeros_of_continuous X b p tr pi z period) gain

set_option maxHeartbeats 1600000 in
/-- The base, marking and cycle family may vary with Y and p. Each
family is chosen before the neighborhood and the tensor comparison. -/
theorem hodge_of_nearbyComparisons
    (cover : forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
      (q : Nat), Exists fun R : TopCat => Exists fun Q : TopCat =>
        Exists fun Z : R -> CycleBase =>
        Exists fun integral : forall t, IsIntegral (Z t).left =>
        Exists fun smooth : forall t, Smooth (Z t).hom =>
        Exists fun projective : forall t, IsProjective (Z t).hom =>
        Exists fun c : R =>
          letI := integral
          letI := smooth
          letI := projective
          Exists fun m : Marking Z c q =>
          Exists fun r : Q -> R =>
          Exists fun y : forall u, CycleSum (Z (r u)) q =>
            Z c = Y /\ m c = LinearMap.id /\ IsClosedMap r /\
              persistentZeros Z c q m r y /\ nearbyComparison Z c q m r y) :
    HodgeConjecture := by
  intro Y _ _ _ q
  refine Exists.elim (cover Y q) (fun R hR => ?_)
  refine Exists.elim hR (fun Q hQ => ?_)
  refine Exists.elim hQ (fun Z hZ => ?_)
  refine Exists.elim hZ (fun integral hi => ?_)
  refine Exists.elim hi (fun smooth hs => ?_)
  refine Exists.elim hs (fun projective hp => ?_)
  refine Exists.elim hp (fun c hc => ?_)
  refine Exists.elim hc (fun m hm => ?_)
  refine Exists.elim hm (fun r hr => ?_)
  refine Exists.elim hr (fun y hy => ?_)
  have eq := hy.1
  subst Y
  exact hodgeSpace_of_nearbyComparison Z c q m r y hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2

end
end LegendreTensor.Hodge
