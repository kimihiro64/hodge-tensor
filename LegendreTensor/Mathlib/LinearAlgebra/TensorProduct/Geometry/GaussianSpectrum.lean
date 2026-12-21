/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.GaussianCuts

/-!
# Spectral realizations of weighted cut prices

Matching every tensor is a stronger requirement than matching products
of shared labels. We characterize the first requirement for finite cut
families and for Gaussian placements. With positive total weight the
realizing point is unique. At zero weight the price contains no information
about the point, but a point must still exist on the site type.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

namespace WeightedCut

universe u

variable {S : Type u} [Fintype S] {T : Type*} [Fintype T]
    {c : T -> S -> Prop} {w : T -> Real}

/-- One spectral point gives the prescribed price on all finite real tensors. -/
def Realizes (c : T -> S -> Prop) (w : T -> Real)
    (f : RingHom (Classes.{u, 0, 0} S Real) NNReal) : Prop :=
  And (Monotone f) (forall {X : S -> Type} [forall s, Fintype (X s)] (A : Tensor Real X),
    price c w A = Finset.univ.sum w * Real.log (f (Classes.ofTensor A) : Real))

variable {f g : RingHom (Classes.{u, 0, 0} S Real) NNReal}

private theorem larger {a b : Real} (ha : 0 <= a) (h : a <= b) :
    Real.log (a + b) <= Real.log b + Real.log 2 := by
  rcases eq_or_lt_of_le (ha.trans h) with hb | hb
  next =>
    have za := le_antisymm (h.trans hb.ge) ha
    rw [za, <- hb, add_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  next =>
    rw [<- Real.log_mul hb.ne' (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)

/-- The sum law of a common point forces the maximum bound, even at
zero total mass. -/
theorem Realizes.maximum (h : Realizes c w f) (hw : forall t, 0 <= w t) :
    MaximumLaw c w (Finset.univ.sum w * Real.log 2) := by
  intro X Y a b A B
  have hw' : 0 <= Finset.univ.sum w := Finset.sum_nonneg fun t _ => hw t
  have add : Classes.ofTensor (direct A B) = Classes.ofTensor A + Classes.ofTensor B := rfl
  rw [h.2, h.2, h.2, add, map_add, NNReal.coe_add, <- mul_max_of_nonneg _ _ hw', <- mul_add]
  apply mul_le_mul_of_nonneg_left _ hw'
  rcases le_total (f (Classes.ofTensor A) : Real) (f (Classes.ofTensor B) : Real) with e | e
  next => exact (larger (NNReal.coe_nonneg _) e).trans (add_le_add_left (le_max_right _ _) _)
  next =>
    rw [add_comm (f (Classes.ofTensor A) : Real)]
    exact (larger (NNReal.coe_nonneg _) e).trans (add_le_add_left (le_max_left _ _) _)

/-- If the cuts are aligned, any positive-weight cut realizes the entire price. -/
theorem Aligned.realizes (h : Aligned c w) (hc : Proper c) (hw : forall t, 0 <= w t)
    (i : T) (hi : 0 < w i) :
    Realizes c w (Classes.cutPoint (c i) (hc i).1 (hc i).2) := by
  classical
  refine And.intro (Classes.cutPoint_mono _ _ _) ?_
  intro X fin A
  rw [price, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rcases eq_or_lt_of_le (hw t) with ht | ht
  next => simp [<- ht]
  next =>
    rw [(h t i ht hi).rank_eq A]
    change _ = w t * Real.log (((flatten (c i) A).rank : NNReal) : Real)
    rw [NNReal.coe_natCast]

variable [Nonempty S]

/-- Site count controls point existence. The positive unordered
splits control simultaneous agreement of all prices. -/
theorem realizes_iff (hc : Proper c) (hw : forall t, 0 <= w t) :
    (Exists fun f => Realizes c w f) <-> And (Nontrivial S) (Aligned c w) := by
  constructor
  next =>
    intro h
    refine And.intro ((Classes.exists_point_iff_nontrivial (F := Real)).mp
      (Exists.intro h.choose h.choose_spec.1)) ?_
    exact ((maximum_iff hc hw _).mp (h.choose_spec.maximum hw)).1
  next =>
    intro h
    by_cases pos : Exists fun t => 0 < w t
    case pos =>
      exact Exists.intro _ (h.2.realizes hc hw pos.choose pos.choose_spec)
    case neg =>
      have zero : w = fun _ => 0 := by
        funext t
        exact le_antisymm (le_of_not_gt (fun ht => pos (Exists.intro t ht))) (hw t)
      have pt := (Classes.exists_point_iff_nontrivial.{u, 0, 0} (F := Real)).mpr h.1
      refine Exists.intro pt.choose (And.intro pt.choose_spec ?_)
      intro X fin A
      simp [price, zero]

/-- At positive total weight the price data determine the entire
homomorphism. Positivity on nonzero classes is essential since the
real logarithm also takes value zero at zero. -/
theorem Realizes.unique (hf : Realizes c w f) (hg : Realizes c w g)
    (pos : 0 < Finset.univ.sum w) : f = g := by
  apply RingHom.ext
  intro a
  by_cases z : a = 0
  case pos => rw [z, map_zero, map_zero]
  case neg =>
    have pf : 0 < (f a : Real) :=
      NNReal.coe_pos.mpr (zero_lt_one.trans_le (Classes.spectral_bounds f hf.1 z).1)
    have pg : 0 < (g a : Real) :=
      NNReal.coe_pos.mpr (zero_lt_one.trans_le (Classes.spectral_bounds g hg.1 z).1)
    have eq (b : Classes.{u, 0, 0} S Real) :
        Finset.univ.sum w * Real.log (f b : Real) =
          Finset.univ.sum w * Real.log (g b : Real) := by
      refine Classes.induction b ?_
      intro B
      exact (hf.2 B.coeff).symm.trans (hg.2 B.coeff)
    apply NNReal.eq
    apply Real.log_injOn_pos pf pg
    apply sub_eq_zero.mp
    apply Or.resolve_left _ pos.ne'
    apply mul_eq_zero.mp
    rw [mul_sub, eq a, sub_self]

/-- A realizing point with positive weight at i must be the rank
functional of the cut at i. -/
theorem Realizes.eq_cutPoint (hf : Realizes c w f) (hc : Proper c)
    (hw : forall t, 0 <= w t) (i : T) (hi : 0 < w i) :
    f = Classes.cutPoint (c i) (hc i).1 (hc i).2 := by
  have h := ((realizes_iff hc hw).mp (Exists.intro f hf)).2
  exact hf.unique (h.realizes hc hw i hi) (hi.trans_le
    (Finset.single_le_sum (f := w) (fun t _ => hw t) (Finset.mem_univ i)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
    [FiniteDimensional Real E] [MeasurableSpace E] [BorelSpace E]
    [DecidableEq S] (x : S -> E)

/-- Simultaneous agreement on all real tensors at the Gaussian width scale. -/
def GaussianRealizes (f : RingHom (Classes.{u, 0, 0} S Real) NNReal) : Prop :=
  And (Monotone f) (forall {X : S -> Type} [forall s, Fintype (X s)] (A : Tensor Real X),
    gaussianPrice x A = gaussianWidth x Finset.univ Finset.univ_nonempty *
      Real.log (f (Classes.ofTensor A) : Real))

open Classical in
/-- Change from the actual iterated integral to the finite representation. -/
theorem gaussian_realizes :
    GaussianRealizes x f <-> Realizes side (gaussianWeight x) f := by
  constructor
  next =>
    intro h
    refine And.intro h.1 ?_
    intro X fin A
    rw [<- (gaussian_price x A).2, gaussian_total]
    exact h.2 A
  next =>
    intro h
    refine And.intro h.1 ?_
    intro X fin A
    rw [(gaussian_price x A).2, <- gaussian_total]
    exact h.2 A

/-- Exact spectral realizability of the integrated logarithmic rank.
At least two sites are needed, but at most two distinct positions may
be occupied. These are different requirements. -/
theorem gaussian_realizes_iff :
    (Exists fun f => GaussianRealizes x f) <-> And (Nontrivial S) (TwoPositions x) := by
  classical
  have align : Aligned side (gaussianWeight x) <-> TwoPositions x := by
    let K := Finset.univ.sum (gaussianWeight x) * Real.log 2
    have a := maximum_iff proper_side (gaussianWeight_nonneg x) K
    have b := gaussian_maximum_iff x K
    rw [<- gaussian_total] at b
    constructor
    next =>
      intro h
      refine (b.mp ?_).1
      intro U V i j A B
      rw [(gaussian_price x (direct A B)).2, (gaussian_price x A).2, (gaussian_price x B).2]
      exact (a.mpr (And.intro h le_rfl)) A B
    next =>
      intro h
      refine (a.mp ?_).1
      intro U V i j A B
      rw [<- (gaussian_price x (direct A B)).2, <- (gaussian_price x A).2,
        <- (gaussian_price x B).2]
      exact (b.mpr (And.intro h le_rfl)) A B
  rw [<- align, <- realizes_iff proper_side (gaussianWeight_nonneg x)]
  exact exists_congr fun _ => gaussian_realizes x

/-- A nonconstant placement has at most one point realizing all prices. -/
theorem GaussianRealizes.unique (hf : GaussianRealizes x f) (hg : GaussianRealizes x g)
    (a b : S) (hne : Not (x a = x b)) : f = g := by
  classical
  have ht : 0 < Finset.univ.sum (gaussianWeight x) := by
    apply lt_of_lt_of_le (dist_pos.mpr hne)
    rw [<- pair_mass, mass]
    refine Finset.sum_le_sum fun P _ => ?_
    split
    next => exact le_rfl
    next => exact gaussianWeight_nonneg x P
  exact ((gaussian_realizes x).mp hf).unique ((gaussian_realizes x).mp hg) ht

/-- For a placement at one position every existing spectral point
gives the zero price. This does not create a point on a singleton. -/
theorem gaussian_realizes_constant (same : forall s t, x s = x t) :
    GaussianRealizes x f <-> Monotone f := by
  classical
  rw [gaussian_realizes]
  refine Iff.intro And.left fun hf => And.intro hf ?_
  intro X fin A
  have zero : gaussianWeight x = fun _ => 0 := by
    funext P
    rcases eq_or_lt_of_le (gaussianWeight_nonneg x P) with z | pos
    next => exact z.symm
    next =>
      let a := Classical.choice (proper_side P).1
      let b := Classical.choice (proper_side P).2
      have eq := (positions_iff x a.val b.val).mp (same _ _) P pos
      exact (b.property (eq.mp a.property)).elim
  simp [price, zero]

end WeightedCut

end TensorGeometry

end
