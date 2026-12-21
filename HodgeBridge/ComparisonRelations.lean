/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ConjugateCycles

/-!
# Rational relations for a simultaneous two-adic comparison

A comparison is required to match the two-adic images of rational
vectors with the same labels. Only linear comparison is considered.
No compatibility with analytic or Galois operations is asserted.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open Module
namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (s : AutoC) (p : Nat)

theorem ambient_finite : Module.Finite Rat (AmbientClass X (2*p)) := by
  have fin : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  exact Module.Finite.of_injective (rationalPeriod X p) (periodEquiv X (2*p)).injective

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem twoMap_injective : Function.Injective (twoMap (AmbientClass X (2*p))) := by
  refine Exists.elim (twoMap_split X p) (fun q hq => ?_)
  exact Function.LeftInverse.injective (show Function.LeftInverse q (twoMap _) from hq)

set_option maxHeartbeats 900000 in
/-- The parameter space can contain all finite combinations of an
infinite family. The two kernels are computed over the rationals. -/
theorem twoComparison_iff_kernel {E : Type} [AddCommGroup E] [Module Rat E]
    (f : HomQ E (AmbientClass X (2*p)))
    (g : HomQ E (AmbientClass (conjX X s) (2*p))) :
    (Exists fun A : twoComparison X s p =>
      forall x, A (twoMap _ (f x)) = twoMap _ (g x)) <->
    finrank Rat (AmbientClass X (2*p)) = finrank Rat (AmbientClass (conjX X s) (2*p)) /\
      LinearMap.ker f = LinearMap.ker g := by
  let V := AmbientClass X (2*p)
  let W := AmbientClass (conjX X s) (2*p)
  constructor
  next =>
    intro h
    refine Exists.elim h (fun A ha => And.intro ?_ ?_)
    next =>
      have dim := A.finrank_eq
      change finrank (Padic 2) (TensorProduct Rat (Padic 2) V) =
        finrank (Padic 2) (TensorProduct Rat (Padic 2) W) at dim
      rwa [finrank_baseChange, finrank_baseChange] at dim
    next =>
      apply Submodule.ext
      intro x
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      calc
        f x = 0 <-> A (twoMap _ (f x)) = A (twoMap V 0) :=
          (A.injective.comp (twoMap_injective X p)).eq_iff.symm
        _ <-> twoMap W (g x) = twoMap W 0 := by rw [ha, map_zero, map_zero, map_zero]
        _ <-> g x = 0 := (twoMap_injective (conjX X s) p).eq_iff
  next =>
    intro h
    have fv : Module.Finite Rat V := ambient_finite X p
    have fw : Module.Finite Rat W := ambient_finite (conjX X s) p
    let e := LinearEquiv.ofFinrankEq V W h.1
    let d := e.symm.toLinearMap.comp g
    have hd : LinearMap.ker f = LinearMap.ker d := by
      rw [h.2]
      apply Submodule.ext
      intro x
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      change g x = 0 <-> e.symm (g x) = 0
      exact (map_eq_zero_iff _ e.symm.injective).symm
    let q := Submodule.quotEquivOfEq _ _ hd
    let lift := (f.quotKerEquivRange.symm.trans q).trans d.quotKerEquivRange
    refine Exists.elim (Submodule.exists_linearEquiv_restrict_eq lift) (fun T hT => ?_)
    have chosen (x : E) : T (f x) = d x := by
      let v := (LinearMap.ker f).mkQ x
      have eq := hT (f.quotKerEquivRange v)
      change (d.quotKerEquivRange (q (f.quotKerEquivRange.symm
        (f.quotKerEquivRange v)))).val = T (f.quotKerEquivRange v).val at eq
      rw [LinearEquiv.symm_apply_apply] at eq
      change (d.quotKerEquivRange (q (Submodule.Quotient.mk x))).val =
        T (f.quotKerEquivRange (Submodule.Quotient.mk x)).val at eq
      unfold q at eq
      rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk,
        LinearMap.quotKerEquivRange_apply_mk] at eq
      exact eq.symm
    refine Exists.intro (LinearEquiv.baseChange Rat (Padic 2) V W (T.trans e)) ?_
    intro x
    unfold twoMap
    change LinearEquiv.baseChange Rat (Padic 2) V W (T.trans e)
      (TensorProduct.tmul Rat (1 : Padic 2) (f x)) = TensorProduct.tmul Rat (1 : Padic 2) (g x)
    rw [LinearEquiv.baseChange_tmul, LinearEquiv.trans_apply, chosen]
    exact congrArg (TensorProduct.tmul Rat (1 : Padic 2)) (e.apply_symm_apply (g x))

/-- Index the components and an arbitrary collection of additional
rational comparison values by disjoint labels. -/
abbrev classLabels (I : Type) :=
  Sum (Subtype fun x : X.left => Order.coheight x = p) I

def taggedClasses {I : Type} (v : I -> AmbientClass X (2*p)) :
    classLabels X p I -> AmbientClass X (2*p) :=
  Sum.elim (fun x => cycleComponentSheafClass X x.val x.property) v

def taggedConjugates {I : Type} (w : I -> AmbientClass (conjX X s) (2*p)) :
    classLabels X p I -> AmbientClass (conjX X s) (2*p) :=
  Sum.elim (fun x => cycleComponentSheafClass (conjX X s) x.val x.property) w

/-- All rational relations on the combined system, including mixed
relations between the components and the prescribed values. -/
def sameRelations {I : Type} (v : I -> AmbientClass X (2*p))
    (w : I -> AmbientClass (conjX X s) (2*p)) : Prop :=
  LinearMap.ker (Finsupp.linearCombination Rat (taggedClasses X p v)) =
    LinearMap.ker (Finsupp.linearCombination Rat (taggedConjugates X s p w))

set_option maxHeartbeats 1000000 in
/-- A single two-adic equivalence must work for all component points
and all the extra labels. Neither index set is required to be finite. -/
theorem exists_compatible_iff {I : Type} (v : I -> AmbientClass X (2*p))
    (w : I -> AmbientClass (conjX X s) (2*p)) :
    (Exists fun A : twoComparison X s p =>
      preservesComponents X s p A /\
      forall i, A (twoMap _ (v i)) = twoMap _ (w i)) <->
    finrank Rat (AmbientClass X (2*p)) = finrank Rat (AmbientClass (conjX X s) (2*p)) /\
      sameRelations X s p v w := by
  let V := taggedClasses X p v
  let W := taggedConjugates X s p w
  let f := Finsupp.linearCombination Rat V
  let g := Finsupp.linearCombination Rat W
  refine Iff.trans ?_ (twoComparison_iff_kernel X s p f g)
  constructor
  next =>
    intro h
    refine Exists.elim h (fun A ha => Exists.intro A ?_)
    have hit (j : classLabels X p I) : A (twoMap _ (V j)) = twoMap _ (W j) := by
      cases j with
      | inl x => exact (ha.1 x.val x.property).symm
      | inr i => exact ha.2 i
    let T := A.toLinearMap.restrictScalars Rat
    intro c
    change T (twoMap _ (f c)) = twoMap _ (g c)
    simp only [f, g, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun y => HSMul.hSMul (c i) y) (hit i)
  next =>
    intro h
    refine Exists.elim h (fun A ha => ?_)
    have hit (j : classLabels X p I) : A (twoMap _ (V j)) = twoMap _ (W j) := by
      have eq := ha (Finsupp.single j 1)
      simp only [f, g, Finsupp.linearCombination_single, one_smul] at eq
      exact eq
    exact Exists.intro A (And.intro
      (fun x hx => (hit (Sum.inl (Subtype.mk x hx))).symm)
      (fun i => hit (Sum.inr i)))

/-- Algebraicity descends if one fixed correspondence of rational
labels respects all mixed relations. Only the indicated label needs
to have an algebraic representative on the conjugate. -/
theorem algebraic_of_sameRelations {I : Type} (v : I -> AmbientClass X (2*p))
    (w : I -> AmbientClass (conjX X s) (2*p))
    (dim : finrank Rat (AmbientClass X (2*p)) = finrank Rat (AmbientClass (conjX X s) (2*p)))
    (rel : sameRelations X s p v w) (j : I)
    (alg : Membership.mem (algebraicCycleClassSpan (conjX X s) p) (w j)) :
    Membership.mem (algebraicCycleClassSpan X p) (v j) := by
  refine Exists.elim ((exists_compatible_iff X s p v w).mpr (And.intro dim rel)) (fun A h => ?_)
  exact algebraic_of_conjugate X s p A h.1 (v j) (w j) (h.2 j).symm alg

set_option maxHeartbeats 1100000 in
/-- One failed class would defeat every proposed matching on every
conjugate of equal Betti dimension. A finite rational combination
witnesses the failure, even for an infinite family of labels. -/
theorem not_hodge_forces_relation_failure (failure : Not HodgeConjecture) :
    Exists fun Y : CycleBase =>
    Exists fun integral : IsIntegral Y.left =>
    Exists fun smooth : Smooth Y.hom =>
    Exists fun projective : IsProjective Y.hom =>
    Exists fun q : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      Exists fun h : hodgeClasses Rat Y q =>
        forall a : AutoC, finrank Rat (AmbientClass Y (2*q)) =
            finrank Rat (AmbientClass (conjX Y a) (2*q)) ->
          forall (I : Type) (v : I -> AmbientClass Y (2*q))
              (w : I -> AmbientClass (conjX Y a) (2*q)) (i : I),
            v i = h.val -> Membership.mem (algebraicCycleClassSpan (conjX Y a) q) (w i) ->
              Exists fun c : Finsupp (classLabels Y q I) Rat =>
                Not (Finsupp.linearCombination Rat (taggedClasses Y q v) c = 0 <->
                  Finsupp.linearCombination Rat (taggedConjugates Y a q w) c = 0) := by
  by_contra no
  apply failure
  intro Y integral smooth projective q h hh
  by_contra outside
  apply no
  refine Exists.intro Y (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro q (Exists.intro (Subtype.mk h hh) ?_)))))
  intro a dim I v w i hi alg
  by_contra none
  have rel : sameRelations Y a q v w := by
    apply Submodule.ext
    intro c
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    by_contra fail
    exact none (Exists.intro c fail)
  have hit := algebraic_of_sameRelations Y a q v w dim rel i alg
  change v i = h at hi
  rw [hi] at hit
  exact outside hit

end
end LegendreTensor.Hodge
