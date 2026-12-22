/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.RetainedPrice
import PeriodSelection

/-!
# Reading a response through both filtered representatives
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open FiniteChannel FiniteChannel.Dyadic FiniteChannel.Dyadic.Plane Matrix.Joint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

section
attribute [local implicit_reducible] TopCat.Sheaf

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2400000 in
omit [IsProjective X.hom] in
/-- Split the rational coefficient inclusion additively on the actual
constant sheaves before passing to holomorphic de Rham cohomology. -/
theorem rational_comparison_injective (n : Nat) :
    Function.Injective (fieldToDeRhamCohomologyLinear Rat X n) := by
  let i := Algebra.linearMap Rat Complex
  have inj : Function.Injective i := (algebraMap Rat Complex).injective
  refine Exists.elim (i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj))
    fun r hr => ?_
  let a := AddCommGrpCat.ofHom (algebraMap Rat Complex).toAddMonoidHom
  let b := AddCommGrpCat.ofHom r.toAddMonoidHom
  have split : CategoryStruct.comp a b = CategoryStruct.id (AddCommGrpCat.of Rat) := by
    ext x
    exact LinearMap.congr_fun hr x
  let L := TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))
  let f := fieldToComplexConstantSheaf Rat X
  have undo : CategoryStruct.comp f (L.map b) = CategoryStruct.id (L.obj (AddCommGrpCat.of Rat)) :=
    (L.map_comp a b).symm.trans ((congrArg L.map split).trans (L.map_id _))
  have faithful : Function.Injective (Sheaf.H.map.{0} f n) := by
    apply Function.LeftInverse.injective (g := Sheaf.H.map.{0} (L.map b) n)
    intro x
    rw [<- Sheaf.H.map_comp_apply]
    refine (congrArg (fun u => Sheaf.H.map.{0} u n x) undo).trans ?_
    rw [Sheaf.H.map_id_apply]
  intro x y eq
  apply faithful
  apply (hypercohomologyAddEquivConstantCohomology Complex X n).symm.injective
  rw [hypercohomologyAddEquivConstantCohomology_symm_map,
    hypercohomologyAddEquivConstantCohomology_symm_map]
  apply (complexConstantCohomologyDeRhamEquiv X (n:Int)).injective
  change hypercohomologyMap X (fieldToHolomorphicDeRhamComplexInt Rat X) n
      ((hypercohomologyAddEquivConstantCohomology Rat X n).symm x) =
    hypercohomologyMap X (fieldToHolomorphicDeRhamComplexInt Rat X) n
      ((hypercohomologyAddEquivConstantCohomology Rat X n).symm y) at eq
  rw [fieldToHolomorphicDeRhamComplexInt, hypercohomologyMap_comp_apply,
    hypercohomologyMap_comp_apply] at eq
  exact eq

end

theorem nonzero_of_exact (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (h : exactPeriodTest X p B v x 1) : Not (v.val = 0) := by
  intro e
  have matchTest : cycleMatch X p B v 1 0 1 := by
    refine Exists.intro 0 ?_
    intro y _
    exact Exists.intro 0 (by rw [e, smul_zero]; simp)
  exact (by decide : Not ((0 : Fin (2^1)) = 1)) ((h.1 0 1).1.mp matchTest)

/-- Both filtered inputs after the comparison, with their original order. -/
abbrev PairTarget := Prod (DeRhamHypercohomology X (2*p : Nat))
  (DeRhamHypercohomology X (2*p : Nat))

def filteredOutput (u v : FilteredSource X p) : PairTarget X p :=
  let F := filteredToDeRhamCohomology X p (2*p : Nat)
  (F u, F v)

omit [IsProjective X.hom] in
theorem output_nonzero (w : hodgeClasses Rat X p) (u v : FilteredSource X p)
    (nz : Not (w.val = 0)) (pair : filteredPair X p w u v) :
    Not (filteredOutput X p u v = 0) := by
  intro eq
  apply nz
  apply rational_comparison_injective X (2*p)
  rw [map_zero, <- pair.1]
  exact congrArg Prod.fst eq

variable {J L : Type} {d : J -> Nat}

/-- A whole selected sum has a linear readout into the two filtered images.
It recovers a nonzero multiple of the prescribed pair on one input and
intertwines every response after comparison. The inputs may mix copies. -/
def readsPair (u v : FilteredSource X p) (T : Templates Complex L d)
    (S : Selection J) (m : Nat) (w : L -> Complex) : Prop :=
  Exists fun n : Nat => Exists fun b : Fin n -> J =>
    S n b /\ (Finset.univ.sum fun k => d (b k)) = m /\
    Exists fun Q : LinearMap (RingHom.id Complex) ((k : Fin n) -> Fin (d (b k)) -> Complex)
        (PairTarget X p) =>
      (forall x, Exists fun s => Exists fun t => filteredOutput X p s t = Q x) /\
      (Exists fun y => Exists fun c : Complex => Not (c = 0) /\
        Q y = HSMul.hSMul c (filteredOutput X p u v)) /\
      forall i x, Q (fun k => T (b k) i (x k)) = HSMul.hSMul (w i) (Q x)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
-- The output is in the upstream hypercohomology universe, with a dependent block domain.
omit [IsProjective X.hom] in
theorem readsPair_iff (u v : FilteredSource X p) (nz : Not (filteredOutput X p u v = 0))
    (T : Templates Complex L d) (S : Selection J) (m : Nat) (w : L -> Complex) :
    readsPair X p u v T S m w <->
      Exists fun j => permits d m S j /\
        Exists fun f : Module.Dual Complex (Fin (d j) -> Complex) =>
          Not (f = 0) /\ forall i x, f (T j i x) = w i * f x := by
  classical
  let W := filteredOutput X p u v
  constructor
  next =>
    intro h
    refine Exists.elim h fun n hn => Exists.elim hn fun b hb =>
      Exists.elim hb.2.2 fun Q hQ => Exists.elim hQ.2.1 fun y hy => Exists.elim hy fun c hc => ?_
    have ny : Not (Q y = 0) := by
      rw [hc.2]
      exact smul_ne_zero hc.1 nz
    let Z := (Bot.bot : Submodule Complex (PairTarget X p))
    refine Exists.elim (Submodule.exists_le_ker_of_notMem
      (show Not (Membership.mem Z (Q y)) from fun e => ny (by simpa [Z] using e)))
      fun f hf => ?_
    have signal : Not (f (Q y) = 0) := fun e => hf.1 (LinearMap.mem_ker.mpr e)
    let E := fun k : Fin n => LinearMap.single Complex
      (fun j : Fin n => Fin (d (b j)) -> Complex) k
    let g := fun k => (f.comp Q).comp (E k)
    have one : Exists fun k => Not (g k = 0) := by
      by_contra! all
      have split : (Finset.univ.sum fun k => E k (y k)) = y := by
        funext k
        rw [Finset.sum_apply]
        simp [E]
      apply signal
      rw [<- split, map_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      exact LinearMap.congr_fun (all k) (y k)
    refine Exists.elim one fun k hk => Exists.intro (b k)
      (And.intro (Exists.intro n (Exists.intro b (And.intro hb.1
        (And.intro hb.2.1 (Exists.intro k rfl))))) (Exists.intro (g k) (And.intro hk ?_)))
    intro i x
    have insert : E k (T (b k) i x) = fun j => T (b j) i (E k x j) := by
      funext j
      by_cases same : j = k
      next => subst j; simp [E]
      next => simp [E, Pi.single_eq_of_ne same]
    change f (Q (E k (T (b k) i x))) = w i * f (Q (E k x))
    rw [insert, hQ.2.2, map_smul]
    rfl
  next =>
    intro h
    refine Exists.elim h fun j hj => Exists.elim hj.2 fun f hf =>
      Exists.elim hj.1 fun n hn => Exists.elim hn fun b hb =>
      Exists.elim hb.2.2 fun k hk => ?_
    subst j
    let g := f.comp (LinearMap.proj k :
      LinearMap (RingHom.id Complex) ((l : Fin n) -> Fin (d (b l)) -> Complex)
        (Fin (d (b k)) -> Complex))
    let Q := g.smulRight W
    refine Exists.intro n (Exists.intro b (And.intro hb.1
      (And.intro hb.2.1 (Exists.intro Q (And.intro ?_ (And.intro ?_ ?_))))))
    next =>
      intro x
      let F := filteredToDeRhamCohomology X p (2*p : Nat)
      have lift (z : FilteredSource X p) : Exists fun a => F a = HSMul.hSMul (g x) (F z) :=
        hodgeFiltration_complex_smul_mem X p (2*p : Nat) (g x)
          (show Membership.mem (hodgeFiltration X p (2*p : Nat)) (F z) from Exists.intro z rfl)
      exact Exists.elim (lift u) fun s hs => Exists.elim (lift v) fun t ht =>
        Exists.intro s (Exists.intro t (Prod.ext hs ht))
    next =>
      have someInput : Exists fun x => Not (f x = 0) := by
        by_contra! no
        exact hf.1 (LinearMap.ext no)
      refine Exists.elim someInput fun x hx => Exists.intro (Pi.single k x)
        (Exists.intro (g (Pi.single k x)) (And.intro ?_ rfl))
      simpa [g] using hx
    next =>
      intro i x
      change HSMul.hSMul (f (T (b k) i (x k))) W =
        HSMul.hSMul (w i) (HSMul.hSMul (f (x k)) W)
      rw [hf.2, smul_smul]

variable {t : Nat} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Measure the residues admitting an exact filtered readout on any
permitted list. The rank allowance on the approximations is unrestricted. -/
def filteredPrice (v : hodgeClasses Rat X p)
    (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t)) : Prop :=
  forall D : Nat, 0 < D ->
    Exists fun w : hodgeClasses Rat X p =>
    Exists fun u : FilteredSource X p => Exists fun l : FilteredSource X p =>
    HSMul.hSMul D w.val = v.val /\ filteredPair X p w u l /\
    filteredPair X p v (HSMul.hSMul D u) (HSMul.hSMul D l) /\
    forall (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t K) d)
      (S : ZMod (2^t) -> Selection J) (m r : Nat),
      0 < m -> (forall z, inClosure T r (S z) (scalar m A z)) ->
      let R := fun z => fun i => response A (Fintype.card K) i z
      let s := tupleMass d (compatible a d m S)
      (forall z, readsPair X p u l T (S z) m (R z) <->
        readsPair X p (HSMul.hSMul D u) (HSMul.hSMul D l) T (S z) m (R z)) /\
      forall (G : Type) [Fintype G] (e : G -> ZMod (2^t)), Function.Injective e ->
        (forall z, readsPair X p u l T (S (e z)) m (R (e z))) ->
        Fintype.card G ^ (Fintype.card K ^ 2) <= s /\
          (s^28 <= 2^(Fintype.card K ^ 2 * t) -> Fintype.card G ^ 28 <= 2^t)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1700000 in
-- Carry the actual pair through the dependent sum and the complex dual.
theorem filtered_price (v : hodgeClasses Rat X p) (nz : Not (v.val = 0))
    (read : fullRankReadings X p v) (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (dist : Function.Injective (fun z => fun i : Letter t K => response A (Fintype.card K) i z)) :
    filteredPrice X p v a A := by
  intro D pos
  refine Exists.elim (read D pos) fun w hw => Exists.elim hw fun u hu =>
    Exists.elim hu fun l hl => ?_
  have nw : Not (w.val = 0) := by
    intro e
    exact nz (hl.1.symm.trans (by rw [e, smul_zero]))
  have small := output_nonzero X p w u l nw hl.2.1
  have big := output_nonzero X p v _ _ nz hl.2.2.1
  refine Exists.intro w (Exists.intro u (Exists.intro l
    (And.intro hl.1 (And.intro hl.2.1 (And.intro hl.2.2.1 ?_)))))
  intro J inst dim T S m r hm h R s
  constructor
  next =>
    intro z
    exact (readsPair_iff X p u l small T (S z) m (R z)).trans
      (readsPair_iff X p _ _ big T (S z) m (R z)).symm
  next =>
    intro G fg e inj keep
    exact quotient_cost a A dist T S hm h e inj
      (fun z => (readsPair_iff X p u l small T (S (e z)) m (R (e z))).mp (keep z))

/-- The cost comparison and the exact test concern one set of labels. -/
def filteredPeriods (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) : Prop :=
  Exists fun q : Nat => Exists fun prime : Nat.Prime q =>
    letI : Fact (Nat.Prime q) := Fact.mk prime
    8*t < q /\ q <= 16*t /\
    Exists fun a : Fin (8*t) -> ZMod q =>
    Exists fun A : Fin (8*t) -> ZMod (2^t) =>
    Exists fun R : Letter t (ZMod q) -> ZMod (2^t) -> Complex =>
      (forall (y : Msg t (ZMod q)) w g,
        score a A R y w g = periodNorm X p v x t (periodIndex t (y w)) (periodIndex t g) /\
        (score a A R y w g = 1 <->
          cycleMatch X p B v t (periodIndex t (y w)) (periodIndex t g))) /\
      actualPrice a A /\ repeatedPrice a A /\ selectedPrice a A /\
      filteredPrice X p v a A

set_option maxHeartbeats 1300000 in
/-- Price the actual and limiting responses on the same period family. -/
theorem filtered_of_exchange (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (ht : 0 < t) (nz : Not (v.val = 0)) (read : fullRankReadings X p v)
    (h : exchangePeriods X p B v x t) : filteredPeriods X p B v x t := by
  refine Exists.elim h.2 fun q hq => Exists.elim hq fun prime data => ?_
  let _ : Fact (Nat.Prime q) := Fact.mk prime
  refine Exists.elim data.2.2 fun a ha => Exists.elim ha fun A hA => ?_
  refine Exists.elim hA fun R hR => ?_
  have size : 8*t < Fintype.card (ZMod q) := by rw [ZMod.card]; exact data.1
  have price := support_price ht size hR.2.2.2.2
  have separate := distinct_responses hR.1
  have lower := actual_price a A separate
  have limit := filtered_price X p v nz read a A separate
  exact Exists.intro q (Exists.intro prime (And.intro data.1 (And.intro data.2.1
    (Exists.intro a (Exists.intro A (Exists.intro R (And.intro hR.2.1
      (And.intro lower (And.intro (repeated_price lower)
        (And.intro (selected_price price) limit))))))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- All clearing factors use the same class, period lattice and observer. -/
theorem not_hodge_filtered_slots (failure : Not HodgeConjecture) :
    Exists fun Y : CycleBase =>
    Exists fun integral : IsIntegral Y.left =>
    Exists fun smooth : Smooth Y.hom =>
    Exists fun projective : IsProjective Y.hom =>
    Exists fun q : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      0 < q /\ Exists fun v : hodgeClasses Rat Y q =>
        fullRankReadings Y q v /\
        Exists fun n : Nat =>
        Exists fun A : Module.Basis (Sum Unit (Fin n)) Rat (PeriodDomain Y q) =>
        Exists fun x : PeriodDomain Y q =>
          integralPeriods Y q A v.val /\ Membership.mem (periodLattice Y q A) x /\
          liftsEverywhere Y q x /\ forall t : Nat, 0 < t ->
            exactPeriodTest Y q A v x t /\ filteredPeriods Y q A v x t := by
  refine Exists.elim (not_hodge_period_exchange failure) (fun Y hy => ?_)
  refine Exists.elim hy (fun integral hi => Exists.elim hi (fun smooth hs => ?_))
  refine Exists.elim hs (fun projective hp => Exists.elim hp (fun q hq => ?_))
  refine Exists.intro Y (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro q ?_))))
  refine And.intro hq.1 ?_
  refine Exists.elim hq.2 (fun v hv => Exists.intro v (And.intro hv.1 ?_))
  refine Exists.elim hv.2 (fun n hn => Exists.elim hn (fun A ha => Exists.elim ha (fun x h => ?_)))
  refine Exists.intro n (Exists.intro A (Exists.intro x
    (And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 ?_)))))
  intro t pos
  have test := (h.2.2.2 t pos).1
  have all := (h.2.2.2 t pos).2
  have nz := nonzero_of_exact Y q A v x (h.2.2.2 1 (by decide)).1
  have price := filtered_of_exchange Y q A v x t pos nz hv.1 all.2.2.2.2.2
  exact And.intro test price

end
end LegendreTensor.Hodge
