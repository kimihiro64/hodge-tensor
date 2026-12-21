/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.NetworkSimplex
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SpectrumCompact

/-!
# Joint optimization for polynomial costs of shared labels

An arbitrary family of upper caps uses one probability vector.
The scalar objective counts repetitions of monomials. Its least
value for a single polynomial is attained by an ordinary point.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {S : Type u} [Fintype S] {I : Type*} [Fintype I]
    {F : Type w} [Field F] {R : I -> S -> Prop}
    {K : I -> Type v} [forall i, Fintype (K i)]

/-- Sum the exponential costs over the supplied row indices. -/
def networkQuote (K : I -> Type v) [forall i, Fintype (K i)]
    {J : Type*} (s : Finset J) (e : J -> I -> Nat) (a : I -> Real) : Real :=
  s.sum fun j => Real.exp (Finset.univ.sum fun i =>
    (e j i : Real) * (a i * Real.log (Fintype.card (K i))))

/-- The objective is monotone in all the weights. Empty alphabets
are excluded by the chosen symbols. -/
theorem networkQuote_mono (z : (i : I) -> K i) {J : Type*} (s : Finset J)
    (e : J -> I -> Nat) {a b : I -> Real} (le : forall i, a i <= b i) :
    networkQuote K s e a <= networkQuote K s e b := by
  refine Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
  apply Finset.sum_le_sum
  intro i _
  let : Nonempty (K i) := Nonempty.intro (z i)
  have ge : 1 <= (Fintype.card (K i) : Real) := by exact_mod_cast Fintype.card_pos
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le i)
    (Real.log_nonneg ge)) (Nat.cast_nonneg _)

private theorem log_label (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f)
    (p : S -> Prop) (hp : Exists p) {A : Type v} [Fintype A] (z : A) :
    Real.log (f (ofTensor (shared F p z)) : Real) =
      labelPrice f 1 p * Real.log (Fintype.card A) := by
  have h := bitPrice_shared f hf 1 p hp.choose hp.choose_spec z
  rw [bitPrice, div_mul_eq_mul_div, one_mul, <- mul_div_assoc] at h
  have eq := congrArg (fun t => t * Real.log 2) h
  have pos := (Real.log_pos one_lt_two).ne'
  rwa [div_mul_cancel_of_imp (fun e => (pos e).elim),
    div_mul_cancel_of_imp (fun e => (pos e).elim)] at eq

/-- Evaluate a whole direct sum at the actual vector of binary prices. -/
theorem networkQuote_eval (f : RingHom (Classes.{u, v, w} S F) NNReal)
    (hf : Monotone f) (ne : forall i, Exists (R i)) (z : (i : I) -> K i)
    {J : Type*} (s : Finset J) (e : J -> I -> Nat) :
    (f (s.sum fun j => networkRow F R z (e j)) : Real) =
      networkQuote K s e (fun i => labelPrice f 1 (R i)) := by
  rw [map_sum, NNReal.coe_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [networkRow, map_prod, NNReal.coe_prod, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  have low := hf (one_le_shared F _ (ne i).choose (ne i).choose_spec (z i))
  rw [map_one] at low
  have pos := NNReal.coe_pos.mpr (zero_lt_one.trans_le low)
  rw [map_pow, NNReal.coe_pow, <- log_label f hf (R i) (ne i) (z i),
    Real.exp_nat_mul, Real.exp_log pos]

variable [Nontrivial S] [DecidableEq I]

/-- All upper caps, even an infinite collection, are tested together
at a single vector of weights. Each cap has a finite list of rows. -/
theorem MinimalNetwork.caps_iff (h : MinimalNetwork R) (F : Type w) [Field F]
    (ne : forall i, Exists (R i)) (z : (i : I) -> K i)
    {D : Type*} {J : D -> Type*} (s : (d : D) -> Finset (J d))
    (e : (d : D) -> J d -> I -> Nat) (b : D -> Real) :
    (Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone f) (forall d,
        (f ((s d).sum fun j => networkRow F R z (e d j)) : Real) <= b d)) <->
    Exists fun a : I -> Real => And (NetworkWeights a)
      (forall d, networkQuote K (s d) (e d) a <= b d) := by
  constructor
  next =>
    intro t
    have norm := network_normalize h.1 ne t.choose t.choose_spec.1
    refine Exists.intro norm.choose (And.intro norm.choose_spec.1 ?_)
    intro d
    have le := t.choose_spec.2 d
    rw [networkQuote_eval t.choose t.choose_spec.1 ne] at le
    exact (networkQuote_mono z _ _ norm.choose_spec.2).trans le
  next =>
    intro t
    have fit := h.realize.{u, v, w} F ne t.choose_spec.1
    refine Exists.intro fit.choose (And.intro fit.choose_spec.1 ?_)
    intro d
    rw [networkQuote_eval fit.choose fit.choose_spec.1 ne, funext fit.choose_spec.2]
    exact t.choose_spec.2 d

/-- Minimize the point value of one arbitrary tensor class. -/
theorem exists_min_point (A : Classes.{u, v, w} S F) :
    Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone f) (forall g : RingHom (Classes.{u, v, w} S F) NNReal,
        Monotone g -> f A <= g A) := by
  have q := (exists_point_iff_nontrivial.{u, v, w} (F := F)).mpr
    (inferInstance : Nontrivial S)
  have ne : (spectralPoints.{u, v, w} S F).Nonempty :=
    Exists.intro q.choose (Exists.intro q.choose (And.intro q.choose_spec rfl))
  have e := isCompact_spectralPoints.exists_isMinOn ne (continuous_apply A).continuousOn
  have k := e.choose_spec.1
  refine Exists.intro k.choose (And.intro k.choose_spec.1 ?_)
  intro g hg
  have t : e.choose A <= g A :=
    e.choose_spec.2 (show Membership.mem (spectralPoints S F) (fun x => g x) from
      Exists.intro g (And.intro hg rfl))
  rwa [k.choose_spec.2] at t

/-- The minimum over ordinary spectral points equals the minimum
over the weight simplex. Both minima are attained at the same value. -/
theorem MinimalNetwork.minimum (h : MinimalNetwork R) (F : Type w) [Field F]
    (ne : forall i, Exists (R i)) (z : (i : I) -> K i)
    {J : Type*} (s : Finset J) (e : J -> I -> Nat) :
    let A := s.sum fun j => networkRow F R z (e j)
    Exists fun a => And (NetworkWeights a) (And
      (forall b, NetworkWeights b -> networkQuote K s e a <= networkQuote K s e b)
      (Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
        And (Monotone f) (And ((f A : Real) = networkQuote K s e a)
          (forall g : RingHom (Classes.{u, v, w} S F) NNReal, Monotone g ->
            networkQuote K s e a <= (g A : Real))))) := by
  let A := s.sum fun j => networkRow F R z (e j)
  have opt := exists_min_point A
  have norm := network_normalize h.1 ne opt.choose opt.choose_spec.1
  let a := norm.choose
  have rep (b) (hb : NetworkWeights b) :
      Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
        And (Monotone f) ((f A : Real) = networkQuote K s e b) := by
    have q := h.realize.{u, v, w} F ne hb
    refine Exists.intro q.choose (And.intro q.choose_spec.1 ?_)
    unfold A
    rw [networkQuote_eval q.choose q.choose_spec.1 ne, funext q.choose_spec.2]
  have low (g : RingHom (Classes.{u, v, w} S F) NNReal) (hg : Monotone g) :
      networkQuote K s e a <= (g A : Real) := by
    apply le_trans _ (NNReal.coe_le_coe.mpr (opt.choose_spec.2 g hg))
    unfold A
    rw [networkQuote_eval opt.choose opt.choose_spec.1 ne]
    exact networkQuote_mono z s e norm.choose_spec.2
  have t := rep a norm.choose_spec.1
  refine Exists.intro a (And.intro norm.choose_spec.1 (And.intro ?_
    (Exists.intro t.choose (And.intro t.choose_spec.1 (And.intro t.choose_spec.2 low)))))
  intro b hb
  have r := rep b hb
  exact (low r.choose r.choose_spec.1).trans_eq r.choose_spec.2

end TensorGeometry.Classes

end
