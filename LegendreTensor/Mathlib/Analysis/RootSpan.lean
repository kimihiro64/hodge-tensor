/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Powers from square roots in a closed linear subspace

For a continuous nonnegative q, the functions sqrt(1 + t q) for t
in any positive set accumulating at zero generate every power of q by
uniform limits and linear combinations. The proof uses positive
divided differences. It does not assume closure under products.
-/

set_option autoImplicit false

noncomputable section

namespace ContinuousMap

private def weight (x : Real) : Real := 1 / (1 + Real.sqrt (1+x))

private theorem weight_continuous : Continuous weight := by
  have h : Continuous (fun x : Real => 1 + Real.sqrt (1+x)) :=
    continuous_const.add (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
  exact continuous_const.div h (fun x => (add_pos_of_pos_of_nonneg zero_lt_one
    (Real.sqrt_nonneg (1+x))).ne')

private theorem weight_zero : weight 0 = 1/2 := by
  rw [weight, add_zero, Real.sqrt_one]
  ring

private theorem weight_identity (x : Real) (hx : 0 <= x) :
    Real.sqrt (1+x) - 1 = x * weight x /\
    1/2 - weight x = x/2 * weight x ^ 2 := by
  have h := Real.sq_sqrt (show 0 <= 1+x by linarith only [hx])
  have pos : 0 < 1 + Real.sqrt (1+x) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  have eq : Real.sqrt (1+x) - 1 = x * weight x := by
    rw [weight, <- mul_div_assoc, mul_one, eq_div_iff pos.ne']
    linarith only [h]
  refine And.intro eq ?_
  have hw : 1 = weight x * (1 + Real.sqrt (1+x)) := (div_eq_iff pos.ne').mp rfl
  linarith only [hw, congrArg (fun a => a * weight x) eq]

private inductive Positive : (Real -> Real) -> Prop
  | var : Positive (fun x => x)
  | add {p q} : Positive p -> Positive q -> Positive (fun x => p x + q x)
  | mul {p q} : Positive p -> Positive q -> Positive (fun x => p x * q x)
  | scale {c : Real} {p} : 0 < c -> Positive p -> Positive (fun x => c * p x)

private theorem Positive.value {p : Real -> Real} (hp : Positive p) : 0 < p (1/2) := by
  induction hp with
  | var => exact div_pos zero_lt_one zero_lt_two
  | add _ _ a b => exact add_pos a b
  | mul _ _ a b => exact mul_pos a b
  | scale h _ a => exact mul_pos h a

private theorem Positive.cont {p : Real -> Real} (hp : Positive p) : Continuous p := by
  induction hp with
  | var => exact continuous_id
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | scale _ _ a => exact continuous_const.mul a

private theorem Positive.step {p : Real -> Real} (hp : Positive p) :
    Exists fun r => Positive r /\ forall x : Real, 0 <= x ->
      p (1/2) - p (weight x) = x/2 * r (weight x) := by
  induction hp with
  | var =>
    refine Exists.intro _ (And.intro (Positive.var.mul Positive.var) ?_)
    intro x hx
    rw [<- pow_two]
    exact (weight_identity x hx).2
  | add _ _ a b =>
    refine Exists.intro _ (And.intro (a.choose_spec.1.add b.choose_spec.1) ?_)
    intro x hx
    linarith only [a.choose_spec.2 x hx, b.choose_spec.2 x hx]
  | @mul p q hp hq a b =>
    refine Exists.intro _ (And.intro
      ((a.choose_spec.1.scale hq.value).add (hp.mul b.choose_spec.1)) ?_)
    intro x hx
    linarith only [congrArg (fun y => q (1/2) * y) (a.choose_spec.2 x hx),
      congrArg (fun y => p (weight x) * y) (b.choose_spec.2 x hx)]
  | @scale c _ hc _ a =>
    refine Exists.intro _ (And.intro (a.choose_spec.1.scale hc) ?_)
    intro x hx
    linarith only [congrArg (fun y => c * y) (a.choose_spec.2 x hx)]

variable {X : Type*} [TopologicalSpace X]

/-- A family of square roots, continuous in the parameter with
    values in the space of continuous real functions. -/
def rootCurve (q : ContinuousMap X Real) : ContinuousMap Real (ContinuousMap X Real) :=
  (ContinuousMap.mk (fun a : Prod Real X => Real.sqrt (1 + a.1 * q a.2))
    (Real.continuous_sqrt.comp (continuous_const.add
      (continuous_fst.mul (q.continuous.comp continuous_snd))))).curry

theorem rootCurve_apply (q : ContinuousMap X Real) (t : Real) (x : X) :
    rootCurve q t x = Real.sqrt (1 + t * q x) := rfl

private def weighted (q : ContinuousMap X Real) (n : Nat) {p : Real -> Real}
    (hp : Positive p) : ContinuousMap Real (ContinuousMap X Real) :=
  (ContinuousMap.mk (fun a : Prod Real X => q a.2 ^ n * p (weight (a.1 * q a.2)))
    (((q.continuous.comp continuous_snd).pow n).mul (hp.cont.comp
      (weight_continuous.comp (continuous_fst.mul (q.continuous.comp continuous_snd)))))).curry

private theorem weighted_apply (q : ContinuousMap X Real) (n : Nat) {p : Real -> Real}
    (hp : Positive p) (t : Real) (x : X) :
    weighted q n hp t x = q x ^ n * p (weight (t * q x)) := rfl

variable {V : Submodule Real (ContinuousMap X Real)}
    {s : Set Real} {q : ContinuousMap X Real}

private theorem zero_parameter (closed : IsClosed (V : Set (ContinuousMap X Real)))
    (limit : Membership.mem (closure s) 0)
    (g : ContinuousMap Real (ContinuousMap X Real))
    (h : forall t, s t -> Membership.mem V (g t)) : Membership.mem V (g 0) :=
  closure_minimal (show Set.Subset s (Set.preimage g (V : Set (ContinuousMap X Real))) from
    fun t ht => h t ht) (closed.preimage g.continuous) limit

private theorem weighted_mem (closed : IsClosed (V : Set (ContinuousMap X Real)))
    (nonneg : forall x, 0 <= q x) (pos : forall t, s t -> 0 < t)
    (limit : Membership.mem (closure s) 0)
    (h : forall t, s t -> Membership.mem V (rootCurve q t)) (n : Nat) :
    Exists fun p => Exists fun hp : Positive p =>
      forall t, s t -> Membership.mem V (weighted q (n+1) hp t) := by
  induction n with
  | zero =>
    refine Exists.intro _ (Exists.intro Positive.var ?_)
    intro t ht
    apply (V.smul_mem_iff (pos t ht).ne').mp
    have eq : HSMul.hSMul t (weighted q (0+1) Positive.var t) =
        rootCurve q t - rootCurve q 0 := by
      apply ContinuousMap.ext
      intro x
      rw [smul_apply, smul_eq_mul, weighted_apply, sub_apply, rootCurve_apply,
        rootCurve_apply, zero_mul, add_zero, Real.sqrt_one, Nat.zero_add, pow_one,
        <- mul_assoc]
      exact (weight_identity _ (mul_nonneg (pos t ht).le (nonneg x))).1.symm
    rw [eq]
    exact V.sub_mem (h t ht) (zero_parameter closed limit _ h)
  | succ n ih =>
    let p := ih.choose
    have hp : Positive p := ih.choose_spec.choose
    have hit : forall t, s t -> Membership.mem V (weighted q (n+1) hp t) :=
      ih.choose_spec.choose_spec
    have step := hp.step
    refine Exists.intro _ (Exists.intro step.choose_spec.1 ?_)
    intro t ht
    apply (V.smul_mem_iff (div_pos (pos t ht) zero_lt_two).ne').mp
    have eq : HSMul.hSMul (t/2) (weighted q (n+1+1) step.choose_spec.1 t) =
        weighted q (n+1) hp 0 - weighted q (n+1) hp t := by
      apply ContinuousMap.ext
      intro x
      rw [smul_apply, smul_eq_mul, weighted_apply, sub_apply, weighted_apply,
        weighted_apply, zero_mul, weight_zero, <- mul_sub,
        step.choose_spec.2 _ (mul_nonneg (pos t ht).le (nonneg x)), pow_succ _ (n+1)]
      ring
    rw [eq]
    exact V.sub_mem (zero_parameter closed limit _ hit) (hit t ht)

/-- Positive square-root parameters accumulating at zero suffice to
    extract all powers, even if V is only a closed linear subspace. -/
theorem pow_mem_of_rootCurve (closed : IsClosed (V : Set (ContinuousMap X Real)))
    (nonneg : forall x, 0 <= q x) (pos : forall t, s t -> 0 < t)
    (limit : Membership.mem (closure s) 0)
    (h : forall t, s t -> Membership.mem V (rootCurve q t)) (n : Nat) :
    Membership.mem V (q ^ n) := by
  cases n with
  | zero =>
    have eq : q ^ 0 = rootCurve q 0 := by
      apply ContinuousMap.ext
      intro x
      rw [pow_zero, one_apply, rootCurve_apply, zero_mul, add_zero, Real.sqrt_one]
    rw [eq]
    exact zero_parameter closed limit _ h
  | succ n =>
    have a := weighted_mem closed nonneg pos limit h n
    have hp := a.choose_spec.choose
    apply (V.smul_mem_iff hp.value.ne').mp
    have eq : HSMul.hSMul (a.choose (1/2)) (q ^ (n+1)) = weighted q (n+1) hp 0 := by
      apply ContinuousMap.ext
      intro x
      rw [smul_apply, smul_eq_mul, pow_apply, weighted_apply, zero_mul, weight_zero, mul_comm]
    rw [eq]
    exact zero_parameter closed limit _ a.choose_spec.choose_spec

/-- Every continuous real-valued function of q then lies in V.
    Products are only taken in the algebra of polynomials in q. -/
theorem comp_mem_of_rootCurve [CompactSpace X] (closed : IsClosed (V : Set (ContinuousMap X Real)))
    (nonneg : forall x, 0 <= q x) (pos : forall t, s t -> 0 < t)
    (limit : Membership.mem (closure s) 0)
    (h : forall t, s t -> Membership.mem V (rootCurve q t)) (g : ContinuousMap Real Real) :
    Membership.mem V (g.comp q) := by
  let A := (Polynomial.aeval (R := Real) q).range
  have sub : Set.Subset (A : Set (ContinuousMap X Real)) (V : Set (ContinuousMap X Real)) := by
    intro f hf
    rw [<- hf.choose_spec]
    change Membership.mem V (Polynomial.aeval q hf.choose)
    induction hf.choose using Polynomial.induction_on' with
    | add p r hp hr =>
      rw [map_add]
      exact V.add_mem hp hr
    | monomial n a =>
      rw [Polynomial.aeval_monomial, <- Algebra.smul_def]
      exact V.smul_mem a (pow_mem_of_rootCurve closed nonneg pos limit h n)
  have hq : Membership.mem A q := Exists.intro Polynomial.X (Polynomial.aeval_X q)
  let v : A := Subtype.mk q hq
  let p : ContinuousMap (Set.Icc (-Norm.norm v) (Norm.norm v)) Real :=
    ContinuousMap.mk (fun u => g u.val) (g.continuous.comp continuous_subtype_val)
  exact closure_minimal sub closed (comp_attachBound_mem_closure A v p)

private theorem secant (f g : ContinuousMap X Real) (n : Nat) :
    Exists fun d : ContinuousMap (Prod Real X) Real =>
      (forall t x, t * d (t,x) = (f x + t*g x)^(n+1) - f x ^ (n+1)) /\
      forall x, d (0,x) = (n+1 : Real) * (g x * f x ^ n) := by
  induction n with
  | zero =>
    refine Exists.intro (g.comp ContinuousMap.snd) (And.intro ?_ ?_)
    next =>
      intro t x
      change t * g x = _
      ring
    next =>
      intro x
      change g x = _
      rw [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one]
  | succ n ih =>
    let d := ih.choose
    let a := fun z : Prod Real X =>
      (f z.2 + z.1 * g z.2) * d z + g z.2 * f z.2 ^ (n+1)
    have cont : Continuous a := by
      have u := f.continuous.comp (continuous_snd (X := Real))
      have v := g.continuous.comp (continuous_snd (X := Real))
      exact ((u.add (continuous_fst.mul v)).mul d.continuous).add (v.mul (u.pow _))
    refine Exists.intro (ContinuousMap.mk a cont) (And.intro ?_ ?_)
    next =>
      intro t x
      change t * ((f x + t*g x) * d (t,x) + g x * f x ^ (n+1)) = _
      have e : t * d (t,x) = _ := ih.choose_spec.1 t x
      rw [mul_add t, mul_left_comm t, e]
      ring
    next =>
      intro x
      change (f x + 0*g x) * d (0,x) + g x * f x ^ (n+1) = _
      have e : d (0,x) = _ := ih.choose_spec.2 x
      rw [e, Nat.cast_succ]
      ring

private theorem mixed_mem [CompactSpace X] (closed : IsClosed (V : Set (ContinuousMap X Real)))
    (a f g : ContinuousMap X Real) (n : Nat)
    (h : forall t : Real, Membership.mem V (a * (f + HSMul.hSMul t g) ^ (n+1))) :
    Membership.mem V (a * g * f ^ n) := by
  have ex := secant f g n
  let d := ex.choose
  let p := ContinuousMap.mk (fun t : Real => a * d.curry t)
    (continuous_const.mul d.curry.continuous)
  have lim : Membership.mem (closure (Set.Ioi (0 : Real))) 0 := by
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr le_rfl
  have hp (t : Real) (ht : 0 < t) : Membership.mem V (p t) := by
    apply (V.smul_mem_iff ht.ne').mp
    have eq : HSMul.hSMul t (p t) =
        a * (f + HSMul.hSMul t g) ^ (n+1) - a * f ^ (n+1) := by
      apply ContinuousMap.ext
      intro x
      rw [smul_apply, smul_eq_mul, sub_apply, mul_apply, pow_apply, add_apply, smul_apply,
        smul_eq_mul, mul_apply, pow_apply]
      change t * (a x * d (t,x)) = _
      have e : t * d (t,x) = _ := ex.choose_spec.1 t x
      rw [mul_left_comm, e, mul_sub]
    have base := h 0
    rw [zero_smul, add_zero] at base
    rw [eq]
    exact V.sub_mem (h t) base
  have eq : p 0 = HSMul.hSMul (n+1 : Real) (a * g * f ^ n) := by
    apply ContinuousMap.ext
    intro x
    rw [smul_apply, smul_eq_mul, mul_apply, mul_apply, pow_apply]
    change a x * d (0,x) = _
    have e : d (0,x) = _ := ex.choose_spec.2 x
    rw [e]
    ring
  have hn : 0 < (n+1 : Real) := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  apply (V.smul_mem_iff hn.ne').mp
  rw [<- eq]
  exact zero_parameter closed lim p hp

/-- For a real family of functions closed under linear combinations,
    membership of all pure powers in V gives every continuous function
    if the family separates points. The argument uses polarization
    inside V before applying Stone-Weierstrass to the generated algebra. -/
theorem mem_of_separating_powers [CompactSpace X]
    (closed : IsClosed (V : Set (ContinuousMap X Real)))
    (D : Set (ContinuousMap X Real)) (ne : D.Nonempty)
    (lin : forall f, D f -> forall g, D g -> forall t : Real, D (f + HSMul.hSMul t g))
    (sep : forall x y : X, Not (x = y) -> Exists fun f => D f /\ Not (f x = f y))
    (powers : forall f, D f -> forall n : Nat, Membership.mem V (f ^ n))
    (u : ContinuousMap X Real) : Membership.mem V u := by
  let A := Algebra.adjoin Real D
  let P := fun a : ContinuousMap X Real =>
    forall f, D f -> forall n : Nat, Membership.mem V (a * f ^ n)
  have step (g : ContinuousMap X Real) (hg : D g) (a : ContinuousMap X Real)
      (ha : P a) : P (a * g) :=
    fun f hf n => mixed_mem closed a f g n (fun t => ha _ (lin f hf g hg t) (n+1))
  have stable (v : ContinuousMap X Real) (hv : Membership.mem A v) :
      forall a, P a -> P (a * v) := by
    unfold A at hv
    induction hv using Algebra.adjoin_induction with
    | mem g hg => exact step g hg
    | algebraMap c =>
      intro a ha f hf n
      rw [mul_comm a, mul_assoc, <- Algebra.smul_def]
      exact V.smul_mem c (ha f hf n)
    | add g k _ _ ih jh =>
      intro a ha f hf n
      rw [mul_add, add_mul]
      exact V.add_mem (ih a ha f hf n) (jh a ha f hf n)
    | mul g k _ _ ih jh =>
      intro a ha
      rw [<- mul_assoc]
      exact jh _ (ih a ha)
  have sub : Set.Subset (A : Set (ContinuousMap X Real)) (V : Set (ContinuousMap X Real)) := by
    intro v hv
    have init : P 1 := by
      intro f hf n
      rw [one_mul]
      exact powers f hf n
    have b := stable v hv 1 init ne.choose ne.choose_spec 0
    rwa [one_mul, pow_zero, mul_one] at b
  have separates : A.SeparatesPoints := by
    intro x y hxy
    have a := sep x y hxy
    exact Exists.intro _ (And.intro (Exists.intro a.choose
      (And.intro (Algebra.subset_adjoin a.choose_spec.1) rfl)) a.choose_spec.2)
  exact closure_minimal sub closed
    (continuousMap_mem_subalgebra_closure_of_separatesPoints A separates u)

/-- Square of the positive part. -/
def positiveSquare (f : ContinuousMap X Real) : ContinuousMap X Real :=
  ContinuousMap.mk (fun x => max 0 (f x) ^ 2) ((continuous_const.max f.continuous).pow 2)

/-- For a separating real family it suffices to test the square
    roots formed from positive parts. The parameter set may vary
    from one member to the next. -/
theorem mem_of_separating_roots [CompactSpace X]
    (closed : IsClosed (V : Set (ContinuousMap X Real)))
    (D : Set (ContinuousMap X Real)) (ne : D.Nonempty)
    (lin : forall f, D f -> forall g, D g -> forall t : Real, D (f + HSMul.hSMul t g))
    (sep : forall x y : X, Not (x = y) -> Exists fun f => D f /\ Not (f x = f y))
    (roots : forall f, D f -> Exists fun a : Set Real =>
      (forall t, a t -> 0 < t) /\ Membership.mem (closure a) 0 /\
      forall t, a t -> Membership.mem V (rootCurve (positiveSquare f) t))
    (u : ContinuousMap X Real) : Membership.mem V u := by
  have nonneg (f : ContinuousMap X Real) (x : X) : 0 <= positiveSquare f x := sq_nonneg _
  have piece (f : ContinuousMap X Real) (hf : D f) (n : Nat) :
      Membership.mem V ((ContinuousMap.mk (fun x : Real => Real.sqrt x ^ n)
        (Real.continuous_sqrt.pow n)).comp (positiveSquare f)) := by
    have a := (roots f hf).choose_spec
    exact comp_mem_of_rootCurve closed (nonneg f) a.1 a.2.1 a.2.2 _
  refine mem_of_separating_powers closed D ne lin sep ?_ u
  intro f hf n
  cases n with
  | zero =>
    have a := (roots f hf).choose_spec
    rw [pow_zero]
    simpa only [pow_zero] using pow_mem_of_rootCurve closed (nonneg f) a.1 a.2.1 a.2.2 0
  | succ n =>
    have neg : D (-f) := by
      have h0 := lin f hf f hf (-1)
      rw [neg_one_smul, add_neg_cancel] at h0
      have h := lin 0 h0 f hf (-1)
      rwa [neg_one_smul, zero_add] at h
    let g := ContinuousMap.mk (fun x : Real => Real.sqrt x ^ (n+1))
      (Real.continuous_sqrt.pow (n+1))
    have eq : f ^ (n+1) = g.comp (positiveSquare f) +
        HSMul.hSMul ((-1 : Real)^(n+1)) (g.comp (positiveSquare (-f))) := by
      apply ContinuousMap.ext
      intro x
      rw [pow_apply, add_apply, smul_apply, smul_eq_mul, comp_apply, comp_apply]
      change f x ^ (n+1) = Real.sqrt (max 0 (f x) ^ 2) ^ (n+1) +
        (-1 : Real) ^ (n+1) * Real.sqrt (max 0 (-f x) ^ 2) ^ (n+1)
      rw [Real.sqrt_sq (le_max_left _ _), Real.sqrt_sq (le_max_left _ _), <- neg_pow]
      rcases le_total 0 (f x) with hx | hx
      case inl =>
        rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), neg_zero,
          zero_pow (Nat.succ_ne_zero _), add_zero]
      case inr =>
        rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx), neg_neg,
          zero_pow (Nat.succ_ne_zero _), zero_add]
    rw [eq]
    exact V.add_mem (piece f hf _) (V.smul_mem _ (piece (-f) neg _))

end ContinuousMap

end
