/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PeriodRecovery
import SignedPowers

/-!
# Realizing a power observer on singular homology

The functional from the tensor construction is fixed throughout.
An answer to a finite selection must see the normalized class as one.
The homology class may vary. The criterion for a common answer tests
whether a fixed finite-dimensional subspace contains answers to all
finite selections.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular

namespace LegendreTensor.Hodge
noncomputable section

variable {V B : Type} [AddCommGroup V] [Module Rat V] [AddCommGroup B] [Module Rat B]
    (H C : Submodule Rat V) (L : LinearMap (RingHom.id Rat) V (Module.Dual Rat B))

/-- Test a Hodge class and a cycle class together. -/
def periodTestMap : LinearMap (RingHom.id Rat) (Prod H C) (Module.Dual Rat B) :=
  L.comp (H.subtype.coprod C.subtype)

/-- Answer the normalized test and all pairs in a chosen set. -/
def answersPeriods (u : Module.Dual Rat H) (h : H)
    (F : Set (Prod H C)) (b : B) : Prop :=
  L h.val b = 1 /\ forall z, Membership.mem F z ->
    periodTestMap H C L z b = u z.1

/-- Every finite test has an answer even without finite Betti numbers.
The extension is made once for the whole span, before choosing F. -/
theorem finite_period_answers (inj : Function.Injective L)
    (u : Module.Dual Rat H) (h : H) (one : u h = 1)
    (kill : visibleClasses H C <= LinearMap.ker u) :
    Exists fun f : Module.Dual Rat (Module.Dual Rat B) =>
      (forall z, f (periodTestMap H C L z) = u z.1) /\
      forall F : Set (Prod H C), F.Finite ->
        Exists fun b => answersPeriods H C L u h F b := by
  let P := periodTestMap H C L
  let g := u.comp (LinearMap.fst Rat H C)
  have inRange : Membership.mem (LinearMap.range P.dualMap) g := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro z hz
    have eq : L (z.1.val + z.2.val) = 0 := LinearMap.mem_ker.mp hz
    have sum : z.1.val + z.2.val = 0 := inj (eq.trans (map_zero L).symm)
    apply LinearMap.mem_ker.mp
    apply kill
    change Membership.mem C z.1.val
    rw [eq_neg_of_add_eq_zero_left sum]
    exact C.neg_mem z.2.property
  refine Exists.elim inRange (fun f hf => ?_)
  have extend (z : Prod H C) : f (P z) = u z.1 := DFunLike.congr_fun hf z
  refine Exists.intro f (And.intro extend ?_)
  intro F hF
  let y : Prod H C := (h, 0)
  let W := Submodule.span Rat (Set.image P (insert y F))
  have finiteW : FiniteDimensional Rat W :=
    FiniteDimensional.span_of_finite Rat ((hF.insert y).image P)
  have q := (Subspace.quotDualCoannihilatorToDual_bijective W).surjective (f.comp W.subtype)
  refine Exists.elim q (fun r hr => ?_)
  refine Exists.elim (Submodule.Quotient.mk_surjective _ r) (fun b hb => ?_)
  rw [<- hb] at hr
  have answer (z : Prod H C) (hz : Membership.mem (insert y F) z) : P z b = u z.1 := by
    have mem : Membership.mem W (P z) := Submodule.subset_span (Set.mem_image_of_mem P hz)
    exact Eq.trans (DFunLike.congr_fun hr (Subtype.mk (P z) mem)) (extend z)
  refine Exists.intro b (And.intro ?_ (fun z hz => answer z (Set.mem_insert_of_mem _ hz)))
  have norm := answer y (Set.mem_insert _ _)
  change L (h.val + (0 : V)) b = u h at norm
  rwa [add_zero, one] at norm


/-- Either a fixed finite-dimensional space answers every test, or
one normalized pair is invisible throughout that space. -/
theorem period_answer_or_escape (u : Module.Dual Rat H) (h : H) (one : u h = 1)
    (E : Submodule Rat B) [FiniteDimensional Rat E] :
    (Exists fun b : E => answersPeriods H C L u h Set.univ b.val) \/
    Exists fun z : Prod H C => u z.1 = 1 /\
      forall b : E, periodTestMap H C L z b.val = 0 := by
  let P := E.subtype.dualMap.comp (periodTestMap H C L)
  let g := u.comp (LinearMap.fst Rat H C)
  by_cases ker : P.ker <= g.ker
  next =>
    left
    have inRange : Membership.mem (LinearMap.range P.dualMap) g := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      exact (Submodule.mem_dualAnnihilator _).mpr (fun z hz => LinearMap.mem_ker.mp (ker hz))
    refine Exists.elim inRange (fun f hf => ?_)
    refine Exists.elim ((Module.evalEquiv Rat E).surjective f) (fun b hb => ?_)
    rw [<- hb, Module.evalEquiv_apply] at hf
    have answer (z : Prod H C) : periodTestMap H C L z b.val = u z.1 :=
      DFunLike.congr_fun hf z
    refine Exists.intro b (And.intro ?_ (fun z _ => answer z))
    have norm := answer (h, 0)
    change L (h.val + (0 : V)) b.val = u h at norm
    rwa [add_zero, one] at norm
  next =>
    right
    by_contra no
    apply ker
    intro z hz
    by_contra seen
    have nz : Not (g z = 0) := seen
    let y := HSMul.hSMul (Inv.inv (g z)) z
    have hy : g y = 1 := by
      unfold y
      rw [map_smul, smul_eq_mul]
      exact (isUnit_iff_ne_zero.mpr nz).inv_mul_cancel
    have vanish : P y = 0 := LinearMap.mem_ker.mp (P.ker.smul_mem _ hz)
    apply no
    exact Exists.intro y (And.intro hy (fun b => DFunLike.congr_fun vanish b))

/-- One common answer exists exactly when the homology needed to
answer all finite selections lies in one finite-dimensional space. -/
theorem global_period_answer_iff (u : Module.Dual Rat H) (h : H) (one : u h = 1) :
    (Exists fun b => answersPeriods H C L u h Set.univ b) <->
      Exists fun E : Submodule Rat B => FiniteDimensional Rat E /\
        forall F : Set (Prod H C), F.Finite ->
          Exists fun b : E => answersPeriods H C L u h F b.val := by
  constructor
  next =>
    intro common
    refine Exists.elim common (fun b hb => ?_)
    let E := Submodule.span Rat ({b} : Set B)
    have mem : Membership.mem E b := Submodule.subset_span (Set.mem_singleton b)
    refine Exists.intro E (And.intro
      (FiniteDimensional.span_of_finite Rat (Set.finite_singleton b)) ?_)
    intro F _
    exact Exists.intro (Subtype.mk b mem) (And.intro hb.1
      (fun z _ => hb.2 z (Set.mem_univ z)))
  next =>
    intro uniform
    refine Exists.elim uniform (fun E hE => ?_)
    have finiteE : FiniteDimensional Rat E := hE.1
    cases period_answer_or_escape H C L u h one E with
    | inl found => exact Exists.elim found (fun b hb => Exists.intro b.val hb)
    | inr out =>
      refine Exists.elim out (fun z hz => ?_)
      refine Exists.elim (hE.2 {z} (Set.finite_singleton z)) (fun b hb => ?_)
      exact False.elim (zero_ne_one ((hz.2 b).symm.trans
        ((hb.2 z (Set.mem_singleton z)).trans hz.1)))

/-- The entire period table of the observer can be recovered on one
homology class if the homology itself is finite dimensional. -/
theorem global_period_answer_of_finite (u : Module.Dual Rat H) (h : H) (one : u h = 1)
    (finite : forall F : Set (Prod H C), F.Finite ->
      Exists fun b => answersPeriods H C L u h F b)
    (dim : FiniteDimensional Rat B) :
    Exists fun b => answersPeriods H C L u h Set.univ b := by
  apply (global_period_answer_iff H C L u h one).mpr
  refine Exists.intro (Top.top : Submodule Rat B) (And.intro (by infer_instance) ?_)
  intro F hF
  refine Exists.elim (finite F hF) (fun b hb => ?_)
  exact Exists.intro (Subtype.mk b (Submodule.mem_top)) hb


/-- In the absence of a common answer the actual period table contains
unit triangular matrices of every order, with the same normalized
value on the distinguished class in every column. -/
theorem period_triangles (u : Module.Dual Rat H) (h : H) (one : u h = 1)
    (finite : forall F : Set (Prod H C), F.Finite ->
      Exists fun b => answersPeriods H C L u h F b)
    (missing : Not (Exists fun b => answersPeriods H C L u h Set.univ b)) (n : Nat) :
    Exists fun z : Fin n -> Prod H C => Exists fun b : Fin n -> B =>
      (forall i, u (z i).1 = 1) /\ (forall j, L h.val (b j) = 1) /\
      forall i j, periodTestMap H C L (z i) (b j) = if j <= i then 1 else 0 := by
  induction n with
  | zero =>
    exact Exists.intro Fin.elim0 (Exists.intro Fin.elim0 (And.intro (fun i => Fin.elim0 i)
      (And.intro (fun j => Fin.elim0 j) (fun i => Fin.elim0 i))))
  | succ n ih =>
    refine Exists.elim ih (fun z hz => ?_)
    refine Exists.elim hz (fun b hb => ?_)
    let E := Submodule.span Rat (Set.range b)
    have dim : FiniteDimensional Rat E := FiniteDimensional.span_of_finite Rat (Set.finite_range b)
    cases period_answer_or_escape H C L u h one E with
    | inl found =>
      refine Exists.elim found (fun v hv => ?_)
      exact False.elim (missing (Exists.intro v.val hv))
    | inr out =>
      refine Exists.elim out (fun x hx => ?_)
      let F := insert x (Set.range z)
      refine Exists.elim (finite F ((Set.finite_range z).insert x)) (fun c hc => ?_)
      refine Exists.intro (Fin.cons x z) (Exists.intro (Fin.cons c b)
        (And.intro ?_ (And.intro ?_ ?_)))
      next =>
        intro i
        cases i using Fin.cases with
        | zero => exact hx.1
        | succ i => simpa only [Fin.cons_succ] using hb.1 i
      next =>
        intro j
        cases j using Fin.cases with
        | zero => exact hc.1
        | succ j => simpa only [Fin.cons_succ] using hb.2.1 j
      next =>
        intro i j
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.zero_le, ite_true]
          cases i using Fin.cases with
          | zero => exact (hc.2 x (Set.mem_insert _ _)).trans hx.1
          | succ i =>
            rw [Fin.cons_succ]
            exact (hc.2 _ (Set.mem_insert_of_mem _ (Set.mem_range_self i))).trans (hb.1 i)
        | succ j =>
          cases i using Fin.cases with
          | zero =>
            have mem : Membership.mem E (b j) :=
              Submodule.subset_span (Set.mem_range_self j)
            simpa using hx.2 (Subtype.mk (b j) mem)
          | succ i => simpa using hb.2.2 i j

/-- All period conclusions use the very same pair as the signed operators. -/
def powerPeriods (T : Submodule Rat H) : Prop :=
  Exists fun u : Module.Dual Rat H =>
  Exists fun h : H =>
    u h = 1 /\ visibleClasses H C <= LinearMap.ker u /\
    (T <= LinearMap.ker u \/ (forall x : T.dualAnnihilator, x.val h = 0)) /\
    (forall (U : Type) [AddCommGroup U] [Module Rat U] (n : Nat), powerTest H u h U n) /\
    (Exists fun f : Module.Dual Rat (Module.Dual Rat B) =>
      forall z, f (periodTestMap H C L z) = u z.1) /\
    (forall F : Set (Prod H C), F.Finite -> Exists fun b => answersPeriods H C L u h F b) /\
    ((Exists fun b => answersPeriods H C L u h Set.univ b) <->
      Exists fun E : Submodule Rat B => FiniteDimensional Rat E /\
        forall F : Set (Prod H C), F.Finite ->
          Exists fun b : E => answersPeriods H C L u h F b.val) /\
    (FiniteDimensional Rat B -> Exists fun b => answersPeriods H C L u h Set.univ b) /\
    (Not (Exists fun b => answersPeriods H C L u h Set.univ b) ->
      forall n : Nat, Exists fun z : Fin n -> Prod H C => Exists fun b : Fin n -> B =>
        (forall i, u (z i).1 = 1) /\ (forall j, L h.val (b j) = 1) /\
        forall i j, periodTestMap H C L (z i) (b j) = if j <= i then 1 else 0)

/-- The only comparison input is injectivity of the period map. -/
theorem powerPeriods_of_witness (inj : Function.Injective L)
    (T : Submodule Rat H) (w : powerWitness H C T) : powerPeriods H C L T := by
  refine Exists.elim w (fun u hu => ?_)
  refine Exists.elim hu (fun h hh => ?_)
  refine Exists.elim (finite_period_answers H C L inj u h hh.1 hh.2.1) (fun f hf => ?_)
  refine Exists.intro u (Exists.intro h ?_)
  exact And.intro hh.1 (And.intro hh.2.1 (And.intro hh.2.2.1 (And.intro hh.2.2.2
    (And.intro (Exists.intro f hf.1) (And.intro hf.2
      (And.intro (global_period_answer_iff H C L u h hh.1)
        (And.intro (global_period_answer_of_finite H C L u h hh.1 hf.2)
          (period_triangles H C L u h hh.1 hf.2))))))))

set_option maxHeartbeats 1400000 in
/-- Apply the actual sheaf-to-singular period comparison. The variety,
degree and all tensor laws come directly from failure of Hodge. -/
theorem not_hodge_forces_periods (failure : Not HodgeConjecture) :
    Exists fun X : CycleBase =>
    Exists fun integral : IsIntegral X.left =>
    Exists fun smooth : Smooth X.hom =>
    Exists fun projective : IsProjective X.hom =>
    Exists fun p : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      let M := hodgeClasses Rat X p
      let A := sSup {Submodule.span Rat {cycleComponentSheafClass X x hx} |
        (x : X.left) (hx : Order.coheight x = p)}
      forall T : Submodule Rat M, powerPeriods M A
        (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap T := by
  refine Exists.elim (not_hodge_forces_powers failure) (fun X hX => ?_)
  refine Exists.elim hX (fun integral hi => ?_)
  refine Exists.elim hi (fun smooth hs => ?_)
  refine Exists.elim hs (fun projective hp => ?_)
  refine Exists.elim hp (fun p h => ?_)
  refine Exists.intro X (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro p ?_))))
  intro M A T
  exact powerPeriods_of_witness M A _ (periodEquiv X (2*p)).injective T (h T)

end
end LegendreTensor.Hodge
