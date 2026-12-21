/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.NetworkSubrank
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PartitionPrices

/-!
# Simultaneous prices on a minimal connecting network

At unit scale every probability vector is the binary price vector
of one point on the entire semiring. Every other point dominates
some such vector. Among connected families even realization of all
the vertices requires each individual label to be essential.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

open WeightedCut

variable {S : Type u} {I : Type*} [Fintype S] [Fintype I]
    {F : Type w} [Field F] {R : I -> S -> Prop}

/-- Probability weights for the input labels. Zero coordinates are allowed. -/
def NetworkWeights (a : I -> Real) : Prop :=
  And (forall i, 0 <= a i) (Finset.univ.sum a = 1)

variable [Nonempty S]

/-- A connecting family must pay for a full bit. -/
theorem network_total (conn : ConnectsReaders (fun _ => True) R Finset.univ)
    (ne : forall i, Exists (R i)) (f : RingHom (Classes.{u, v, w} S F) NNReal)
    (hf : Monotone f) : 1 <= Finset.univ.sum (fun i => labelPrice f 1 (R i)) := by
  have t := labelPrice_network f hf zero_le_one (fun _ => True) R Finset.univ
    (Exists.intro (Classical.arbitrary S) trivial) (fun i _ => ne i) conn
  rwa [labelPrice_all] at t

/-- Normalize the actual prices to a probability vector no larger
than the original price in any coordinate. -/
theorem network_normalize (conn : ConnectsReaders (fun _ => True) R Finset.univ)
    (ne : forall i, Exists (R i)) (f : RingHom (Classes.{u, v, w} S F) NNReal)
    (hf : Monotone f) :
    Exists fun a : I -> Real => And (NetworkWeights a)
      (forall i, a i <= labelPrice f 1 (R i)) := by
  let p := fun i => labelPrice f 1 (R i)
  let m := Finset.univ.sum p
  have ge : 1 <= m := network_total conn ne f hf
  have pos := zero_lt_one.trans_le ge
  have nn (i : I) : 0 <= p i :=
    (labelPrice_bounds f hf zero_le_one (R i) (ne i).choose (ne i).choose_spec).1
  refine Exists.intro (fun i => p i / m) (And.intro (And.intro ?_ ?_) ?_)
  next => exact fun i => div_nonneg (nn i) pos.le
  next =>
    rw [<- Finset.sum_div]
    exact div_self pos.ne'
  next => exact fun i => div_le_self (nn i) ge

variable [DecidableEq I]

omit [Nonempty S] [Fintype S] in
/-- One proper cut per essential label gives exactly the prescribed
separating mass, simultaneously for every choice of weights. -/
theorem MinimalNetwork.mass_basis (h : MinimalNetwork R) :
    Exists fun c : I -> S -> Prop => And (Proper c)
      (forall (a : I -> Real) (i : I), mass c a (R i) = a i) := by
  classical
  let c := h.cuts.choose
  have q := h.cuts.choose_spec
  refine Exists.intro c (And.intro ?_ ?_)
  next =>
    intro i
    exact And.intro (Nonempty.intro (Subtype.mk _ (q i).1.1.choose_spec.2))
      (Nonempty.intro (Subtype.mk _ (q i).1.2.choose_spec.2))
  next =>
    intro a i
    have key (j : I) : Separates (c j) (R i) <-> i = j := by
      rw [<- (q j).2 i]
      simp only [c, Separates, SplitsReaders, and_comm]
    rw [mass, Finset.sum_eq_single i]
    next => exact ite_eq_left ((key i).mpr rfl)
    next => exact fun j _ hj => ite_eq_right (fun t => hj ((key j).mp t).symm)
    next => simp

omit [Nonempty S] in
/-- All weights at once, at a single ordinary spectral point over
any field. The proof uses the upper estimate from the chosen cuts. -/
theorem MinimalNetwork.realize [Nontrivial S] (h : MinimalNetwork R)
    (F : Type w) [Field F] (ne : forall i, Exists (R i))
    {a : I -> Real} (ha : NetworkWeights a) :
    Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone f) (forall i, labelPrice f 1 (R i) = a i) := by
  let c := h.mass_basis.choose
  have hc : Proper c := h.mass_basis.choose_spec.1
  have ma : forall i, mass c a (R i) = a i := h.mass_basis.choose_spec.2 a
  have pos : 0 < Finset.univ.sum a := zero_lt_one.trans_eq ha.2.symm
  have e := exists_dominated.{u, v, w} (F := F) hc ha.1 pos
  have b : Below c a e.choose := e.choose_spec
  have total : (Finset.univ.sum fun i => mass c a (R i)) <= Finset.univ.sum a :=
    (Finset.sum_congr rfl (fun i _ => ma i)).le
  refine Exists.intro e.choose (And.intro b.1 ?_)
  intro i
  have p := b.network_eq hc pos.le R Finset.univ (fun j _ => ne j)
    h.1 total (Finset.mem_univ i)
  exact (congrArg (fun t => labelPrice e.choose t (R i)) ha.2.symm).trans (p.trans (ma i))

omit [Nonempty S] in
/-- Among connected families the ability to realize every probability
vector is equivalent to minimality. A redundant input cannot take all
the price while its connected complement is free. -/
theorem minimalNetwork_iff_prices [Nontrivial S] (F : Type w) [Field F]
    (R : I -> S -> Prop) (ne : forall i, Exists (R i))
    (conn : ConnectsReaders (fun _ => True) R Finset.univ) :
    MinimalNetwork R <-> forall a : I -> Real, NetworkWeights a ->
      Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
        And (Monotone f) (forall i, labelPrice f 1 (R i) = a i) := by
  constructor
  next => exact fun h _ ha => h.realize F ne ha
  next =>
    intro all
    refine And.intro conn ?_
    intro i drop
    let a := fun j => if j = i then (1 : Real) else 0
    have ha : NetworkWeights a := by
      constructor
      next => intro j; unfold a; split <;> simp
      next => simp [a]
    have e := all a ha
    have bound := labelPrice_network e.choose e.choose_spec.1 zero_le_one
      (fun _ => True) R (Finset.univ.erase i) (Exists.intro (Classical.arbitrary S) trivial)
      (fun j _ => ne j) drop
    have zero : (Finset.univ.erase i).sum
        (fun j => labelPrice e.choose 1 (R j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      exact (e.choose_spec.2 j).trans (ite_eq_right (Finset.mem_erase.mp hj).1)
    rw [labelPrice_all, zero] at bound
    exact zero_lt_one.not_ge bound

end TensorGeometry.Classes

end
