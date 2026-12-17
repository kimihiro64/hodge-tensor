/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.StarTensor

/-!
# Several weighted stars at a common center

An extension may minimize one profile and fail on another. A single
center meets every budget exactly when the star minimum for each list
of requests is at most its total budget. Repetitions are permitted.
The sharp common shift is a supremum of normalized aggregate deficits.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w t

variable {I : Type u} {F : Type w} [Fintype I] [Field F] {J : Type t}

/-- Weighted distance of a fixed center. -/
def starCost (g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal) (n : I -> Nat) :
    Real := Finset.univ.sum (fun i => (n i : Real) * wireDist g 1 none (some i))

/-- One extension must work simultaneously for every request. -/
def HasStarCenter (f : RingHom (Classes.{u, max v u, w} I F) NNReal)
    (n : J -> I -> Nat) (r : J -> Real) : Prop :=
  Exists fun g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal =>
    And (Monotone g) (And (forall a, g (regroup some a) = f a)
      (forall j, starCost g (n j) <= r j))

variable {f : RingHom (Classes.{u, max v u, w} I F) NNReal}
    {g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal}

private def bits (r : Real) : Real := Real.exp (r * Real.log 2)

private theorem bits_add (a b : Real) : bits (a+b) = bits a * bits b := by
  rw [bits, bits, bits, add_mul, Real.exp_add]

private theorem bits_le (a b : Real) : bits a <= bits b <-> a <= b := by
  have pos := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
  rw [bits, bits, Real.exp_le_exp]
  exact Iff.intro (fun h => le_of_mul_le_mul_right h pos)
    (fun h => mul_le_mul_of_nonneg_right h pos.le)

private theorem bits_cost (hg : Monotone g) (n : I -> Nat) :
    bits (starCost g n) = (g (starClass F n) : Real) := by
  have h := hg (one_le_star F n)
  rw [map_one] at h
  have pos : 0 < (g (starClass F n) : Real) :=
    NNReal.coe_lt_coe.mpr (zero_lt_one.trans_le h)
  have p := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
  rw [bits, starCost, <- bitPrice_star g hg, bitPrice, one_div_mul_eq_div]
  have e (a : Real) : a / Real.log 2 * Real.log 2 = a :=
    ((div_eq_iff p.ne').mp rfl).symm
  rw [e, Real.exp_log pos]

/-- Costs at one center add, even when different profiles overlap. -/
theorem starCost_add (g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal)
    (a b : I -> Nat) : starCost g (a+b) = starCost g a + starCost g b := by
  simp only [starCost, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

private theorem cost_zero (g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal) :
    starCost g 0 = 0 := by simp [starCost]

private theorem wordList (n : J -> I -> Nat) (r : J -> Real)
    {d : Classes.{u, max v u, w} (Option I) F} {y : Real}
    (w : ExactWord (Sum.elim (regroup some) (fun j => starClass F (n j)))
      (Sum.elim (fun a => (f a : Real)) (fun j => bits (r j))) (fun _ => True) d y) :
    Exists fun L : List J =>
      forall h : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal,
        Monotone h -> (forall a, h (regroup some a) = f a) ->
        (h d : Real) * bits (L.map r).sum = y * bits (starCost h (L.map n).sum) := by
  induction w with
  | nat k =>
    refine Exists.intro [] ?_
    intro h _ _
    rw [map_natCast, NNReal.coe_natCast, List.map_nil, List.map_nil, List.sum_nil,
      List.sum_nil, cost_zero]
  | input i _ =>
    cases i with
    | inl a =>
      refine Exists.intro [] ?_
      intro h _ old
      change (h (regroup some a) : Real) * bits _ = (f a : Real) * bits _
      simp only [old, List.map_nil, List.sum_nil, cost_zero]
    | inr j =>
      refine Exists.intro [j] ?_
      intro h hh _
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Sum.elim_inr, bits_cost hh]
      exact mul_comm _ _
  | mul _ _ l t =>
    refine Exists.intro (l.choose ++ t.choose) ?_
    intro h hh old
    rw [map_mul, NNReal.coe_mul, List.map_append, List.sum_append, List.map_append,
      List.sum_append, starCost_add, bits_add, bits_add, mul_mul_mul_comm,
      l.choose_spec h hh old, t.choose_spec h hh old, mul_mul_mul_comm]

variable [Nonempty I]

private theorem lowerCost (hf : Monotone f) (hg : Monotone g)
    (old : forall a, g (regroup some a) = f a) (n : I -> Nat) :
    sSup (starRates f n) <= starCost g n :=
  (weighted_star_minimum f hf n).2 (Exists.intro g
    (And.intro hg (And.intro old rfl)))

/-- Simultaneous feasibility at a single center. The family of requests
    may be infinite. The lists are finite and can repeat requests. -/
theorem hasStarCenter_iff (hf : Monotone f) (n : J -> I -> Nat) (r : J -> Real) :
    HasStarCenter f n r <->
      forall L : List J, sSup (starRates f (L.map n).sum) <= (L.map r).sum := by
  constructor
  case mp =>
    intro e L
    have q := e.choose_spec
    refine (lowerCost hf q.1 q.2.1 _).trans ?_
    induction L with
    | nil => rw [List.map_nil, List.map_nil, List.sum_nil, List.sum_nil, cost_zero]
    | cons j L ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, starCost_add]
      exact add_le_add (q.2.2 j) ih
  case mpr =>
    intro checks
    let X := fun j => starClass.{u,v,w} F (n j)
    let p := fun j => bits (r j)
    have pos (j) : 0 <= p j := (Real.exp_pos _).le
    have feasible : ExtensionTest some f X p := by
      intro d y w a le
      have e := wordList (f := f) n r w
      let L := e.choose
      have h := (weighted_star_minimum f hf (L.map n).sum).1
      let g := h.choose
      have hg : Monotone g := h.choose_spec.1
      have old : forall a, g (regroup some a) = f a := h.choose_spec.2.1
      have pay : starCost g (L.map n).sum <= (L.map r).sum :=
        h.choose_spec.2.2.ge.trans (checks L)
      have base := hg le
      rw [old] at base
      refine (NNReal.coe_le_coe.mpr base).trans ?_
      apply le_of_mul_le_mul_right _ (show 0 < bits (L.map r).sum from Real.exp_pos _)
      rw [e.choose_spec g hg old]
      exact mul_le_mul_of_nonneg_left ((bits_le _ _).mpr pay) (w.priced.nonneg
        (fun j => by
          cases j with
          | inl b => exact (f b).2
          | inr i => exact pos i))
    have e := (exists_extension_iff some f hf X p pos).mpr feasible
    refine Exists.intro e.choose (And.intro e.choose_spec.1 (And.intro e.choose_spec.2.1 ?_))
    intro j
    apply (bits_le _ _).mp
    rw [bits_cost e.choose_spec.1]
    exact e.choose_spec.2.2 j

/-- Average budget deficits of nonempty finite lists. Values are signed. -/
def starDeficits (f : RingHom (Classes.{u, max v u, w} I F) NNReal)
    (n : J -> I -> Nat) (r : J -> Real) : Set Real := fun y =>
  Exists fun L : List J => And (0 < L.length)
    (y = (sSup (starRates f (L.map n).sum) - (L.map r).sum) / L.length)

private theorem sumShift (r : J -> Real) (z : Real) (L : List J) :
    (L.map (fun i => r i + z)).sum = (L.map r).sum + z * L.length := by
  induction L with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, List.length_cons,
      Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    ac_rfl

/-- Uniformly increasing the budgets by z suffices precisely when no
    finite list has an average deficit larger than z. -/
theorem star_shift_iff (hf : Monotone f) (n : J -> I -> Nat) (r : J -> Real) (z : Real) :
    HasStarCenter f n (fun i => r i + z) <->
      forall y, starDeficits f n r y -> y <= z := by
  have norm (L : List J) (hL : 0 < L.length) :
      sSup (starRates f (L.map n).sum) <= (L.map (fun i => r i + z)).sum <->
        (sSup (starRates f (L.map n).sum) - (L.map r).sum) / L.length <= z := by
    have pos : 0 < (L.length : Real) := Nat.cast_pos.mpr hL
    have cancel (b : Real) : b / L.length * L.length = b :=
      ((div_eq_iff pos.ne').mp rfl).symm
    rw [sumShift]
    constructor
    case mp =>
      intro h
      apply le_of_mul_le_mul_right _ pos
      rw [cancel]
      exact sub_le_iff_le_add'.mpr h
    case mpr =>
      intro h
      have l := mul_le_mul_of_nonneg_right h pos.le
      rw [cancel] at l
      exact sub_le_iff_le_add'.mp l
  rw [hasStarCenter_iff hf]
  constructor
  case mp =>
    intro all y h
    rw [h.choose_spec.2]
    exact (norm _ h.choose_spec.1).mp (all _)
  case mpr =>
    intro b L
    by_cases pos : 0 < L.length
    case pos => exact (norm L pos).mpr (b _ (Exists.intro L (And.intro pos rfl)))
    have empty : L = [] := Classical.byContradiction (fun h => pos (List.length_pos_iff.mpr h))
    have i := Classical.arbitrary I
    have e := exists_geodesic_extension f hf i i 0 le_rfl zero_le_one
    rw [empty, List.map_nil, List.map_nil, List.sum_nil, List.sum_nil]
    exact (lowerCost hf e.choose_spec.1 e.choose_spec.2.1 0).trans (cost_zero e.choose).le

/-- Exact minimax budget shift. A negative optimum is uniform slack,
    zero is the boundary, and a positive optimum is the necessary
    extra allowance. The infimum over extensions is achieved. -/
theorem star_minimax [Finite J] [Nonempty J] (hf : Monotone f)
    (n : J -> I -> Nat) (r : J -> Real) :
    IsLeast {z : Real | HasStarCenter f n (fun i => r i + z)}
      (sSup (starDeficits f n r)) := by
  have ne : (starDeficits f n r).Nonempty :=
    Exists.intro _ (Exists.intro [Classical.arbitrary J]
      (And.intro (Nat.succ_pos 0) rfl))
  have bd : BddAbove (starDeficits f n r) := by
    let i := Classical.arbitrary I
    have e := exists_geodesic_extension f hf i i 0 le_rfl zero_le_one
    let loss := fun j => starCost e.choose (n j) - r j
    have b := Finite.bddAbove_range loss
    have h : HasStarCenter f n (fun j => r j + b.choose) := by
      refine Exists.intro e.choose (And.intro e.choose_spec.1
        (And.intro e.choose_spec.2.1 ?_))
      intro j
      exact sub_le_iff_le_add'.mp (b.choose_spec (Exists.intro j rfl))
    exact Exists.intro b.choose (fun y => (star_shift_iff hf n r b.choose).mp h y)
  refine And.intro ((star_shift_iff hf n r _).mpr (fun _ hy => le_csSup bd hy)) ?_
  intro z hz
  exact csSup_le ne (fun _ hy => (star_shift_iff hf n r z).mp hz _ hy)

private theorem jointLower (hf : Monotone f) (hg : Monotone g)
    (old : forall a, g (regroup some a) = f a) (n : J -> I -> Nat) (L : List J) :
    (L.map (fun j => sSup (starRates f (n j)))).sum <= starCost g (L.map n).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, cost_zero, le_refl]
  | cons j l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, starCost_add]
    exact add_le_add (lowerCost hf hg old _) ih

/-- The total penalty for using one center is nonnegative. -/
theorem star_superadditive (hf : Monotone f) (n : J -> I -> Nat) (L : List J) :
    (L.map (fun j => sSup (starRates f (n j)))).sum <=
      sSup (starRates f (L.map n).sum) := by
  have e := (weighted_star_minimum f hf (L.map n).sum).1
  exact (jointLower hf e.choose_spec.1 e.choose_spec.2.1 n L).trans e.choose_spec.2.2.ge

/-- The individually optimal costs are simultaneously attainable exactly
    when the minimum at the sum equals the sum of the minima. -/
theorem common_minimum_iff (hf : Monotone f) (n : J -> I -> Nat) (L : List J) :
    (Exists fun h : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal =>
      And (Monotone h) (And (forall a, h (regroup some a) = f a)
        (forall j, Membership.mem L j -> starCost h (n j) = sSup (starRates f (n j))))) <->
      sSup (starRates f (L.map n).sum) =
        (L.map (fun j => sSup (starRates f (n j)))).sum := by
  constructor
  case mp =>
    intro h
    apply le_antisymm _ (star_superadditive hf n L)
    let b := h.choose
    have hg : Monotone b := h.choose_spec.1
    have old : forall a, b (regroup some a) = f a := h.choose_spec.2.1
    have eq : forall i, Membership.mem L i -> starCost b (n i) = sSup (starRates f (n i)) :=
      h.choose_spec.2.2
    refine (lowerCost hf hg old _).trans ?_
    clear_value b
    clear h
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil, cost_zero, le_refl]
    | cons j l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, starCost_add]
      exact add_le_add (eq j (List.mem_cons.mpr (Or.inl rfl))).le
        (ih (fun i hi => eq i (List.mem_cons.mpr (Or.inr hi))))
  case mpr =>
    intro eq
    have e := (weighted_star_minimum f hf (L.map n).sum).1
    let b := e.choose
    have hg : Monotone b := e.choose_spec.1
    have old : forall a, b (regroup some a) = f a := e.choose_spec.2.1
    have bound : starCost b (L.map n).sum <= (L.map (fun j => sSup (starRates f (n j)))).sum :=
      e.choose_spec.2.2.ge.trans eq.le
    refine Exists.intro b (And.intro hg (And.intro old ?_))
    clear_value b
    clear e eq
    induction L with
    | nil => intro j hj; exact False.elim (List.not_mem_nil hj)
    | cons j l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, starCost_add] at bound
      have hj := lowerCost hf hg old (n j)
      have hl := jointLower hf hg old n l
      intro i hi
      rcases List.mem_cons.mp hi with he | hm
      case inl => subst i; exact le_antisymm (by linarith only [bound, hl]) hj
      case inr => exact ih (by linarith only [bound, hj]) i hm

end TensorGeometry.Classes

end
