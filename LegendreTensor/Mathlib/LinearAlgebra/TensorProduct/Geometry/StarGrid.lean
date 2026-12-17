/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Order.FrequencyRounding
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.StarBudgets

/-!
# Finite bounds for the common-center minimax cost

The grid consists of nonnegative integer multiplicities of total mass N.
Every grid score is a lower bound on the optimal uniform shift. Testing
all grid scores gives an upper bound after charging for rounding. Bounds
on the star capacities can be supplied independently of rounding.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open FrequencyRounding

universe u v w t

variable {I : Type u} {F : Type w} [Fintype I] [Field F] {J : Type t} [Fintype J]
    {f : RingHom (Classes.{u, max v u, w} I F) NNReal}
    {g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal}
    {N : Nat}

open Classical in
/-- A finite grid with a fixed denominator. -/
def requestGrid (J : Type t) [Fintype J] (N : Nat) : Finset (J -> Nat) :=
  (Finset.univ.image (fun x : J -> Fin (N+1) => fun j => (x j).val)).filter
    (fun b => Finset.univ.sum b = N)

/-- Each admissible count vector occurs, including those with zero coordinates. -/
theorem mem_requestGrid (b : J -> Nat) :
    Membership.mem (requestGrid J N) b <-> Finset.univ.sum b = N := by
  classical
  rw [requestGrid, Finset.mem_filter]
  refine Iff.intro And.right ?_
  intro h
  have le (j : J) : b j <= N := by
    rw [<- h]
    exact Finset.single_le_sum (f := b) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  let c := fun j => Fin.mk (b j) (Nat.lt_succ_of_le (le j))
  exact And.intro (Finset.mem_image.mpr (Exists.intro c (And.intro (Finset.mem_univ _) rfl))) h

/-- Combined profile of a multiplicity vector, with repetitions charged. -/
def gridProfile (n : J -> I -> Nat) (b : J -> Nat) : I -> Nat :=
  fun i => Finset.univ.sum fun j => b j * n j i

/-- Total quoted budget at these multiplicities. -/
def gridBudget (r : J -> Real) (b : J -> Nat) : Real :=
  Finset.univ.sum fun j => (b j : Real) * r j

/-- The normalized deficit with a supplied evaluation of the aggregate
    profiles. The denominator will be positive in all estimate statements. -/
def gridScore (r : J -> Real) (N : Nat) (G : (J -> Nat) -> Real) (b : J -> Nat) : Real :=
  (G b - gridBudget r b) / N

/-- A uniform spread of the costs before subtracting budgets. -/
def StarSpread (f : RingHom (Classes.{u, max v u, w} I F) NNReal)
    (n : J -> I -> Nat) (R : Real) : Prop :=
  forall h : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal,
    Monotone h -> (forall a, h (regroup some a) = f a) ->
      forall j k, starCost h (n j) - starCost h (n k) <= R

omit [Fintype J] in
/-- A spread certificate using only the weights. Each individual
    binary wire distance lies in the unit interval. -/
theorem starSpread_of_weights (n : J -> I -> Nat) {R : Real}
    (h : forall j k, Finset.univ.sum (fun i =>
      max ((n j i : Real) - n k i) 0) <= R) : StarSpread f n R := by
  intro g hg _ j k
  unfold starCost
  rw [<- Finset.sum_sub_distrib]
  refine le_trans ?_ (h j k)
  apply Finset.sum_le_sum
  intro i _
  have dist := labelPrice_bounds g hg zero_le_one
    (fun s => Or (s = none) (s = some i)) none (Or.inl rfl)
  rw [<- sub_mul]
  have q := mul_le_mul (le_max_left ((n j i : Real) - n k i) 0)
    dist.2 dist.1 (le_max_right _ _)
  rw [mul_one] at q
  exact q

private theorem bill_eq (g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal)
    (b : J -> Nat) (n : J -> I -> Nat) (r : J -> Real) :
    bill b (fun j => starCost g (n j)) r = starCost g (gridProfile n b) - gridBudget r b := by
  simp only [bill, starCost, gridProfile, gridBudget, Nat.cast_sum, Nat.cast_mul,
    mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

omit [Fintype I] in
private theorem count_list (n : J -> I -> Nat) (r : J -> Real) (L : List J) :
    Exists fun a : J -> Nat => And (Finset.univ.sum a = L.length)
      (And (gridProfile n a = (L.map n).sum) (gridBudget r a = (L.map r).sum)) := by
  classical
  induction L with
  | nil =>
    refine Exists.intro (fun _ => 0) (And.intro (by simp) (And.intro ?_ ?_))
    next => funext i; simp [gridProfile]
    next => simp [gridBudget]
  | cons j l ih =>
    let a := ih.choose
    let b := fun k => (if k = j then 1 else 0) + a k
    have h : gridProfile n a = (l.map n).sum := ih.choose_spec.2.1
    have p : gridBudget r a = (l.map r).sum := ih.choose_spec.2.2
    refine Exists.intro b (And.intro ?_ (And.intro ?_ ?_))
    next =>
      have m : Finset.univ.sum a = l.length := ih.choose_spec.1
      simp [b, Finset.sum_add_distrib, m, add_comm]
    next =>
      rw [List.map_cons, List.sum_cons, <- h]
      funext i
      simp [gridProfile, b, add_mul, Finset.sum_add_distrib, ite_mul]
    next =>
      rw [List.map_cons, List.sum_cons, <- p]
      simp [gridBudget, b, add_mul, Finset.sum_add_distrib, ite_mul, apply_ite Nat.cast]

/-- Minimum of the aggregate star problem at the given multiplicities. -/
def gridCapacity (f : RingHom (Classes.{u, max v u, w} I F) NNReal)
    (n : J -> I -> Nat) (b : J -> Nat) : Real :=
  sSup (starRates f (gridProfile n b))

private theorem ratio_le {x z : Real} (hN : 0 < N) :
    x / N <= z <-> x <= (N : Real)*z := by
  have pos : (0 : Real) < N := Nat.cast_pos.mpr hN
  have eq : x / N * N = x := ((div_eq_iff pos.ne').mp rfl).symm
  rw [mul_comm (N : Real)]
  constructor
  case mp =>
    intro h
    exact eq.ge.trans (mul_le_mul_of_nonneg_right h pos.le)
  case mpr =>
    intro h
    apply le_of_mul_le_mul_right _ pos
    exact eq.le.trans h

variable [Nonempty J]

/-- Even a one-element support is allowed. -/
theorem requestGrid_nonempty (J : Type t) [Fintype J] [Nonempty J] (N : Nat) :
    (requestGrid J N).Nonempty := by
  classical
  refine Exists.intro (fun j => if j = Classical.arbitrary J then N else 0)
    ((mem_requestGrid _).mpr ?_)
  simp

/-- The worst score among all multiplicity vectors of the given mass. -/
def gridBest (r : J -> Real) (N : Nat) (G : (J -> Nat) -> Real) : Real :=
  gridScore r N G (Finset.exists_max_image (requestGrid J N)
    (gridScore r N G) (requestGrid_nonempty J N)).choose

/-- The finite maximum is attained by an admissible vector. -/
theorem gridBest_spec (r : J -> Real) (N : Nat) (G : (J -> Nat) -> Real) :
    IsGreatest {y | Exists fun b : J -> Nat =>
      And (Finset.univ.sum b = N) (y = gridScore r N G b)} (gridBest r N G) := by
  have e := Finset.exists_max_image (requestGrid J N) (gridScore r N G)
    (requestGrid_nonempty J N)
  refine And.intro (Exists.intro e.choose
    (And.intro ((mem_requestGrid _).mp e.choose_spec.1) rfl)) ?_
  intro y hy
  rw [hy.choose_spec.2]
  exact e.choose_spec.2 _ ((mem_requestGrid _).mpr hy.choose_spec.1)

variable [Nonempty I]

/-- Every single multiplicity vector gives a lower bound. -/
theorem star_grid_lower (hf : Monotone f) (n : J -> I -> Nat) (r : J -> Real)
    (hN : 0 < N) (b : J -> Nat) (hb : Finset.univ.sum b = N) :
    gridScore r N (gridCapacity f n) b <= sSup (starDeficits f n r) := by
  let z := sSup (starDeficits f n r)
  have e : HasStarCenter f n (fun j => r j + z) := (star_minimax hf n r).1
  have low := (weighted_star_minimum f hf (gridProfile n b)).2
    (Exists.intro e.choose (And.intro e.choose_spec.1 (And.intro e.choose_spec.2.1 rfl)))
  have cost : bill b (fun j => starCost e.choose (n j)) r <= (N : Real)*z := by
    calc
      _ <= Finset.univ.sum (fun j => (b j : Real)*z) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
          (sub_le_iff_le_add'.mpr (e.choose_spec.2.2 j)) (Nat.cast_nonneg _))
      _ = _ := by rw [<- Finset.sum_mul, <- Nat.cast_sum, hb]
  rw [bill_eq] at cost
  exact (ratio_le hN).mpr ((sub_le_sub low le_rfl).trans cost)

/-- The optimizing extension may depend on the grid point. Its costs
    also bound the original aggregate from above, before averaging. -/
theorem star_grid_upper (hf : Monotone f) (n : J -> I -> Nat) (r : J -> Real)
    {z R : Real} (hR : 0 <= R) (spread : StarSpread f n R) (hN : 0 < N)
    (checks : forall b : J -> Nat, Finset.univ.sum b = N ->
      gridScore r N (gridCapacity f n) b <= z) :
    sSup (starDeficits f n r) <= z + R * Fintype.card J / (4 * (N : Real)) := by
  apply (star_minimax hf n r).2
  apply (star_shift_iff hf n r _).mpr
  intro y hy
  have u := count_list n r hy.choose
  rw [hy.choose_spec.2]
  apply (ratio_le hy.choose_spec.1).mpr
  apply bound_grid hy.choose_spec.1 hN u.choose_spec.1 r _ z R hR
  intro b hb
  have e := (weighted_star_minimum f hf (gridProfile n b)).1
  let c := fun j => starCost e.choose (n j)
  have k := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  refine Exists.intro c (Exists.intro (c k.choose)
    (And.intro (fun j => k.choose_spec.2 j (Finset.mem_univ _))
      (And.intro ?_ (And.intro ?_ ?_))))
  next =>
    intro j
    exact sub_le_iff_le_add'.mp
      (spread e.choose e.choose_spec.1 e.choose_spec.2.1 j k.choose)
  next =>
    unfold c
    rw [bill_eq, u.choose_spec.2.1, u.choose_spec.2.2]
    exact sub_le_sub ((weighted_star_minimum f hf _).2 (Exists.intro e.choose
      (And.intro e.choose_spec.1 (And.intro e.choose_spec.2.1 rfl)))) le_rfl
  next =>
    have eq : gridCapacity f n b = starCost e.choose (gridProfile n b) := e.choose_spec.2.2
    unfold c
    rw [bill_eq, <- eq]
    exact (ratio_le hN).mp (checks b hb)

/-- Certified bounds for the exact optimum. The evaluation bounds are
    on total capacities, prior to dividing by N. Only the upper estimate
    pays for frequency rounding. -/
theorem star_grid_bounds (hf : Monotone f) (n : J -> I -> Nat) (r : J -> Real)
    {R : Real} (hR : 0 <= R) (spread : StarSpread f n R) (hN : 0 < N)
    (lo hi : (J -> Nat) -> Real)
    (cert : forall b, Membership.mem (requestGrid J N) b ->
      And (lo b <= gridCapacity f n b) (gridCapacity f n b <= hi b)) :
    And (gridBest r N lo <= sSup (starDeficits f n r))
      (sSup (starDeficits f n r) <= gridBest r N hi + R * Fintype.card J / (4 * (N : Real))) := by
  have monotoneScore (b : J -> Nat) (A B : (J -> Nat) -> Real) (h : A b <= B b) :
      gridScore r N A b <= gridScore r N B b :=
    div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (Nat.cast_nonneg _)
  constructor
  case left =>
    have e := (gridBest_spec r N lo).1
    rw [e.choose_spec.2]
    have hb := e.choose_spec.1
    exact (monotoneScore e.choose _ _ (cert _ ((mem_requestGrid _).mpr hb)).1).trans
      (star_grid_lower hf n r hN _ hb)
  case right =>
    apply star_grid_upper hf n r hR spread hN
    intro b hb
    exact (monotoneScore b _ _ (cert _ ((mem_requestGrid _).mpr hb)).2).trans
      ((gridBest_spec r N hi).2 (Exists.intro b (And.intro hb rfl)))

end TensorGeometry.Classes

end
