/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ContractionSpecialization
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.RankSelector

/-!
# Countably many cycle families

Individual homology tests can use different sets of fibers. The exceptional
set depends only on the projections of the parameter spaces. Extract a
single finite basis of periods that can be realized in every fiber.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular NumberField Module
namespace LegendreTensor.Hodge
noncomputable section

variable {T I : Type*} (X : T -> CycleBase)
    [forall t, IsIntegral (X t).left] [forall t, Smooth (X t).hom]
    [forall t, IsProjective (X t).hom] (b : T) (p : Nat)
    (tr : Marking X b p) {P : I -> Type*}
    (pi : forall i, P i -> T) (z : forall i u, CycleSum (X (pi i u)) p)

/-- Periods contributed by families that reach the whole base. -/
def dominatingMarks : Set (Dual Rat (PeriodDomain (X b) p)) :=
  {v | Exists fun i => Function.Surjective (pi i) /\
    Exists fun u => fiberMark X b p tr (pi i) (z i) u = v}

/-- A strict adelic saving in a specified family over a specified point. -/
def savingAt (x : PeriodDomain (X b) p) (i : I) (t : T) : Prop :=
  Exists fun K : Type => Exists fun fld : Field K =>
    Exists fun num : NumberField K => Exists fun a : Nat => Exists fun M : Nat =>
      letI := fld
      letI := num
      0 < a /\ a + a <= M /\
        placeSaving X b p tr (pi i) (z i) (Dual.eval Rat _ x) {t} K a M

theorem savingAt_detects (x : PeriodDomain (X b) p) (i : I) (t : T)
    (h : savingAt X b p tr pi z x i t) :
    Exists fun u => pi i u = t /\ Not (fiberMark X b p tr (pi i) (z i) u x = 0) := by
  refine Exists.elim h (fun K hf => ?_)
  refine Exists.elim hf (fun fld hn => ?_)
  refine Exists.elim hn (fun num ha => ?_)
  refine Exists.elim ha (fun a hm => ?_)
  refine Exists.elim hm (fun M test => ?_)
  let l := Dual.eval Rat (PeriodDomain (X b) p) x
  refine Exists.elim ((placeSaving_iff X b p tr (pi i) (z i) l {t} K test.1 test.2.1).mp
    test.2.2) (fun u hu => ?_)
  exact Exists.intro u hu

/-- Fibers admitting a strict saving for this particular test. -/
def savingFibers (x : PeriodDomain (X b) p) : Set T :=
  {t | Exists fun i => savingAt X b p tr pi z x i t}

/-- On a proper image there is a nonzero equation of degree at most
d in the specified coordinate. Measure the sample over the same field. -/
def degreeWitness (x : PeriodDomain (X b) p) : Prop :=
  Exists fun i => Exists fun t => savingAt X b p tr pi z x i t /\
    Exists fun k : Subfield Complex => Exists fun r : T -> Complex => Exists fun d : Nat =>
      (Not (Function.Surjective (pi i)) -> Exists fun f : Polynomial k =>
        Not (f = 0) /\ f.natDegree <= d /\
          forall u, Polynomial.aeval (r (pi i u)) f = 0) /\
      (IsAlgebraic k (r t) -> d < (minpoly k (r t)).natDegree)

set_option maxHeartbeats 1000000 in
/-- Only the family producing the saving needs to beat its degree
bound. Transcendental samples work at any finite bound. -/
theorem degreeWitness_detects (x : PeriodDomain (X b) p)
    (hit : degreeWitness X b p tr pi z x) :
    Exists fun v => Membership.mem (dominatingMarks X b p tr pi z) v /\ Not (v x = 0) := by
  refine Exists.elim hit (fun i hi => ?_)
  refine Exists.elim hi (fun t ht => ?_)
  refine Exists.elim (savingAt_detects X b p tr pi z x i t ht.1) (fun u hu => ?_)
  refine Exists.intro (fiberMark X b p tr (pi i) (z i) u)
    (And.intro (Exists.intro i (And.intro ?_ (Exists.intro u rfl))) hu.2)
  by_contra miss
  refine Exists.elim ht.2 (fun k hk => ?_)
  refine Exists.elim hk (fun r hr => ?_)
  refine Exists.elim hr (fun d hd => ?_)
  refine Exists.elim (hd.1 miss) (fun f hf => ?_)
  have zero : Polynomial.aeval (r t) f = 0 := by rw [<- hu.1]; exact hf.2.2 u
  have alg : IsAlgebraic k (r t) := Exists.intro f (And.intro hf.1 zero)
  exact (not_lt_of_ge ((Polynomial.natDegree_le_of_dvd (minpoly.dvd k (r t) zero)
    hf.1).trans hf.2.1)) (hd.2 alg)

/-- The image consists of the parameters where the rank of a
rectangular matrix pencil is at most q. A sample has to beat only
the rank of the moving part, over the field of the presentation. -/
def pencilWitness (r : T -> Complex) (x : PeriodDomain (X b) p) : Prop :=
  Exists fun i => Exists fun t => savingAt X b p tr pi z x i t /\
    Exists fun k : Subfield Complex => Exists fun m : Nat => Exists fun n : Nat =>
    Exists fun A : Matrix (Fin m) (Fin n) k => Exists fun B : Matrix (Fin m) (Fin n) k =>
    Exists fun q : Nat =>
      (forall s, Membership.mem (Set.range (pi i)) s <->
        (A.map (algebraMap k Complex) +
          HSMul.hSMul (r s) (B.map (algebraMap k Complex))).rank <= q) /\
      (IsAlgebraic k (r t) -> B.rank < (minpoly k (r t)).natDegree)

set_option maxHeartbeats 1000000 in
/-- A point outside the projecting family selects a minor. The
resulting equation vanishes on that entire family. -/
theorem degreeWitness_of_pencil (r : T -> Complex) (x : PeriodDomain (X b) p)
    (hit : pencilWitness X b p tr pi z r x) : degreeWitness X b p tr pi z x := by
  refine Exists.elim hit (fun i hi => ?_)
  refine Exists.elim hi (fun t ht => ?_)
  refine Exists.elim ht.2 (fun k hk => ?_)
  refine Exists.elim hk (fun m hm => ?_)
  refine Exists.elim hm (fun n hn => ?_)
  refine Exists.elim hn (fun A hA => ?_)
  refine Exists.elim hA (fun B hB => ?_)
  refine Exists.elim hB (fun q hq => ?_)
  refine Exists.intro i (Exists.intro t (And.intro ht.1 (Exists.intro k
    (Exists.intro r (Exists.intro B.rank (And.intro ?_ hq.2))))))
  intro proper
  have miss : Exists fun s => Not (Membership.mem (Set.range (pi i)) s) :=
    not_forall.mp proper
  refine Exists.elim miss (fun s hs => ?_)
  have large := lt_of_not_ge (fun h => hs ((hq.1 s).mpr h))
  refine Exists.elim (Matrix.exists_rank_drop_polynomial A B (r s)) (fun f hf => ?_)
  refine Exists.intro f (And.intro ?_ (And.intro hf.1 ?_))
  next =>
    intro zero
    apply hf.2.1
    rw [zero, map_zero]
  next =>
    intro u
    exact hf.2.2 _ (lt_of_le_of_lt ((hq.1 _).mp (Set.mem_range_self u)) large)

variable [TopologicalSpace T]

/-- On a dense subset the family projects exactly where a fixed
system over k has a complex point. Only the embedding of k varies.
The successful test is required at just one of these parameters. -/
def equationWitness (x : PeriodDomain (X b) p) : Prop :=
  Exists fun i => Exists fun S : Set T => Dense S /\ Exists fun t : S =>
    savingAt X b p tr pi z x i t.val /\
    Exists fun k : Type => Exists fun fld : Field k =>
      letI := fld
      Exists fun n : Nat => Exists fun J : Ideal (MvPolynomial (Fin n) k) =>
      Exists fun e : S -> RingHom k Complex =>
        forall s : S, Membership.mem (Set.range (pi i)) s.val <->
          letI := (e s).toAlgebra
          Exists fun y : Fin n -> Complex => J <= MvPolynomial.vanishingIdeal k {y}

set_option maxHeartbeats 1200000 in
/-- A solution for one embedding makes the ideal proper. A maximal
ideal above it supplies a fresh solution for every embedding. Only
the marked period on the initial fiber is used for detection. -/
theorem equationWitness_detects (closed : forall i, IsClosed (Set.range (pi i)))
    (x : PeriodDomain (X b) p) (hit : equationWitness X b p tr pi z x) :
    Exists fun v => Membership.mem (dominatingMarks X b p tr pi z) v /\ Not (v x = 0) := by
  refine Exists.elim hit (fun i hi => ?_)
  refine Exists.elim hi (fun S hs => ?_)
  have dense := hs.1
  refine Exists.elim hs.2 (fun t ht => ?_)
  refine Exists.elim (savingAt_detects X b p tr pi z x i t.val ht.1) (fun u hu => ?_)
  refine Exists.intro (fiberMark X b p tr (pi i) (z i) u)
    (And.intro (Exists.intro i (And.intro ?_ (Exists.intro u rfl))) hu.2)
  have atpoint : Membership.mem (Set.range (pi i)) t.val := Exists.intro u hu.1
  refine Exists.elim ht.2 (fun k hk => ?_)
  refine Exists.elim hk (fun fld hf => ?_)
  refine Exists.elim hf (fun n hn => ?_)
  refine Exists.elim hn (fun J hj => ?_)
  refine Exists.elim hj (fun e describe => ?_)
  have proper : Not (J = Top.top) := by
    let alg := (e t).toAlgebra
    refine Exists.elim ((describe t).mp atpoint) (fun y hy => ?_)
    apply (Ideal.ne_top_iff_one J).mpr
    intro h
    have zero := (MvPolynomial.mem_vanishingIdeal_singleton_iff y 1).mp (hy h)
    exact one_ne_zero ((map_one (MvPolynomial.aeval y)).symm.trans zero)
  refine Exists.elim (Ideal.exists_le_maximal J proper) (fun M hM => ?_)
  have sub : Set.Subset S (Set.range (pi i)) := by
    intro a ha
    let s : S := Subtype.mk a ha
    let alg := (e s).toAlgebra
    apply (describe s).mpr
    refine Exists.elim
      (MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Complex hM.1) (fun y hy => ?_)
    refine Exists.intro y ?_
    rw [<- hy]
    exact hM.2
  intro a
  exact (closure_minimal sub (closed i)) (dense a)

/-- Fix one coordinate and tensor comparison. The successful fibers, cycle
families, number fields and moduli may all depend on the test.
One fiber suffices for a suitable pencil or a common system of equations. -/
def genericComparison : Prop :=
  Exists fun r : T -> Complex =>
  Exists fun D : Submodule Rat (Dual Rat (PeriodDomain (X b) p)) =>
    uniformRecovery (testedPeriods (X b) p) D LinearMap.id /\
      forall x : PeriodDomain (X b) p, (Exists fun d : D => Not (d.val x = 0)) ->
        Or (Not (IsMeagre (savingFibers X b p tr pi z x)))
          (Or (pencilWitness X b p tr pi z r x) (equationWitness X b p tr pi z x))

variable [Countable I] [PreirreducibleSpace T]

set_option maxHeartbeats 1000000 in
/-- An observer vanishing on the dominating marks can only save
on a meagre set. The same exceptional union works for all observers. -/
theorem meagre_of_annihilates (closed : forall i, IsClosed (Set.range (pi i)))
    (x : PeriodDomain (X b) p)
    (zero : forall v, Membership.mem (dominatingMarks X b p tr pi z) v -> v x = 0) :
    IsMeagre (savingFibers X b p tr pi z x) := by
  let E := fun i => {t | Membership.mem (Set.range (pi i)) t /\ Not (Function.Surjective (pi i))}
  have small (i : I) : IsMeagre (E i) := by
    by_cases full : Function.Surjective (pi i)
    next =>
      have eq : E i = (Bot.bot : Set T) := Set.eq_empty_of_forall_notMem (fun _ h => h.2 full)
      rw [eq]
      exact (isClosed_empty.isNowhereDense_iff.mpr interior_empty).isMeagre
    next =>
      have thin : IsNowhereDense (Set.range (pi i)) := by
        rw [(closed i).isNowhereDense_iff, <- Set.not_nonempty_iff_eq_empty]
        intro ne
        have dense := (isOpen_interior.dense ne).closure_eq
        have inc := closure_mono (interior_subset (s := Set.range (pi i)))
        rw [dense, (closed i).closure_eq] at inc
        exact full (fun t => inc (Set.mem_univ t))
      exact thin.isMeagre.mono (fun _ h => h.1)
  apply (isMeagre_iUnion small).mono
  intro t ht
  refine Exists.elim ht (fun i h => ?_)
  refine Exists.elim (savingAt_detects X b p tr pi z x i t h) (fun u hu => ?_)
  apply Set.subset_iUnion E i
  refine And.intro (Exists.intro u hu.1) ?_
  intro full
  exact hu.2 (zero _ (Exists.intro i (And.intro full (Exists.intro u rfl))))

set_option maxHeartbeats 1000000 in
/-- The countable family criterion forces the entire tested space
into the span of the dominating marks. -/
theorem genericComparison_le (closed : forall i, IsClosed (Set.range (pi i)))
    (gain : genericComparison X b p tr pi z) :
    testedPeriods (X b) p <= Submodule.span Rat (dominatingMarks X b p tr pi z) := by
  have dim : Module.Finite Rat (PeriodDomain (X b) p) :=
    period_homology_finite (X b) (2*p)
  refine Exists.elim gain (fun r hr => ?_)
  refine Exists.elim hr (fun D hd => ?_)
  refine le_trans (uniformRecovery_le _ _ _ hd.1) ?_
  let S := Submodule.span Rat (dominatingMarks X b p tr pi z)
  have eq : S.dualCoannihilator.dualAnnihilator = S :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  intro v hv
  change Membership.mem S v
  rw [<- eq, Submodule.mem_dualAnnihilator]
  intro x hx
  by_contra ne
  have zero : forall w, Membership.mem (dominatingMarks X b p tr pi z) w -> w x = 0 :=
    fun w hw => (Submodule.mem_dualCoannihilator _).mp hx w (Submodule.subset_span hw)
  refine Or.elim (hd.2 x (Exists.intro (Subtype.mk v hv) ne)) ?_ ?_
  next => exact fun large => large (meagre_of_annihilates X b p tr pi z closed x zero)
  next =>
    intro single
    have witness := single.elim
      (fun hit => degreeWitness_detects X b p tr pi z x
        (degreeWitness_of_pencil X b p tr pi z r x hit))
      (equationWitness_detects X b p tr pi z closed x)
    exact witness.elim fun w hw => hw.2 (zero w hw.1)

variable [forall i, TopologicalSpace (P i)] [forall i, PreconnectedSpace (P i)]
    (cont : forall i x, Continuous (fun u => (fiberMark X b p tr (pi i) (z i) u x : Real)))

include cont in
omit [TopologicalSpace T] [Countable I] [PreirreducibleSpace T] in
/-- A dominating mark can be realized by a cycle in every fiber. -/
theorem dominatingMarks_realize (v : Dual Rat (PeriodDomain (X b) p))
    (hv : Membership.mem (dominatingMarks X b p tr pi z) v) (t : T) :
    Exists fun i => Exists fun u => pi i u = t /\ fiberMark X b p tr (pi i) (z i) u = v := by
  refine Exists.elim hv (fun i hi => ?_)
  refine Exists.elim hi.2 (fun w hw => ?_)
  refine Exists.elim (hi.1 t) (fun u hu => ?_)
  refine Exists.intro i (Exists.intro u (And.intro hu ?_))
  rw [<- hw]
  apply LinearMap.ext
  intro x
  let f := fun a => fiberMark X b p tr (pi i) (z i) a x
  have rat : Continuous f := Rat.isEmbedding_coe_real.continuous_iff.mpr (cont i x)
  exact (isPreconnected_univ.image f rat.continuousOn).subsingleton
    (Set.mem_image_of_mem f (Set.mem_univ u)) (Set.mem_image_of_mem f (Set.mem_univ w))

include cont in
set_option maxHeartbeats 1300000 in
/-- At most the Betti number of common periods suffice simultaneously
for all tests. Each period has actual representatives over every point. -/
theorem finite_common_periods (closed : forall i, IsClosed (Set.range (pi i)))
    (gain : genericComparison X b p tr pi z) :
    Exists fun F : Finset (Dual Rat (PeriodDomain (X b) p)) =>
      F.card <= finrank Rat (PeriodDomain (X b) p) /\
      testedPeriods (X b) p <= Submodule.span Rat (F : Set _) /\
      forall v, Membership.mem F v -> forall t : T,
        Exists fun i => Exists fun u => pi i u = t /\ fiberMark X b p tr (pi i) (z i) u = v := by
  have dim : Module.Finite Rat (PeriodDomain (X b) p) :=
    period_homology_finite (X b) (2*p)
  let S := dominatingMarks X b p tr pi z
  refine Exists.elim (Submodule.exists_finset_span_eq_linearIndepOn Rat S) (fun F h => ?_)
  refine Exists.intro F (And.intro ?_ (And.intro ?_ ?_))
  next =>
    rw [h.2.1]
    exact (Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq
  next =>
    rw [h.2.2.1]
    exact genericComparison_le X b p tr pi z closed gain
  next =>
    intro v hv t
    exact dominatingMarks_realize X b p tr pi z cont v (h.1 hv) t

include cont in
set_option maxHeartbeats 1200000 in
/-- Specialize the finite set of periods to actual algebraic cycles. -/
theorem hodgeSpace_of_genericComparison (htr : tr b = LinearMap.id)
    (closed : forall i, IsClosed (Set.range (pi i)))
    (gain : genericComparison X b p tr pi z) :
    hodgeClasses Rat (X b) p <= algebraicCycleClassSpan (X b) p := by
  refine Exists.elim (finite_common_periods X b p tr pi z cont closed gain) (fun F h => ?_)
  let L := (periodEquiv (X b) (2*p)).toAddMonoidHom.toRatLinearMap
  have inj : Function.Injective L := (periodEquiv (X b) (2*p)).injective
  apply (Submodule.map_le_map_iff_of_injective inj _ _).mp
  refine le_trans h.2.1 ?_
  apply Submodule.span_le.mpr
  intro v hv
  refine Exists.elim (h.2.2 v hv b) (fun i hi => ?_)
  refine Exists.elim hi (fun u hu => ?_)
  rw [<- hu.2]
  exact markedPeriod_at_center X b p tr htr (pi i u) hu.1 (z i u)

set_option maxHeartbeats 1700000 in
/-- The countable sequence can depend on the variety and codimension.
No bound on cycle degrees or a common set of successful fibers is assumed. -/
theorem hodge_of_genericComparisons
    (cover : forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
      (q : Nat), Exists fun R : TopCat => Exists fun Q : Nat -> TopCat =>
        Exists fun Z : R -> CycleBase =>
        Exists fun integral : forall t, IsIntegral (Z t).left =>
        Exists fun smooth : forall t, Smooth (Z t).hom =>
        Exists fun projective : forall t, IsProjective (Z t).hom =>
        Exists fun c : R =>
          letI := integral
          letI := smooth
          letI := projective
          Exists fun m : Marking Z c q =>
          Exists fun r : forall i, Q i -> R =>
          Exists fun y : forall i u, CycleSum (Z (r i u)) q =>
            Z c = Y /\ m c = LinearMap.id /\ PreirreducibleSpace R /\
            (forall i, PreconnectedSpace (Q i)) /\
            (forall i, IsClosed (Set.range (r i))) /\
            (forall i x, Continuous (fun u => (fiberMark Z c q m (r i) (y i) u x : Real))) /\
            genericComparison Z c q m (P := fun i => Q i) r y) :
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
  have irr : PreirreducibleSpace R := hy.2.2.1
  have conn : forall i, PreconnectedSpace (Q i) := hy.2.2.2.1
  exact hodgeSpace_of_genericComparison Z c q m (P := fun i => Q i) r y
    hy.2.2.2.2.2.1 hy.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.2

end
end LegendreTensor.Hodge
