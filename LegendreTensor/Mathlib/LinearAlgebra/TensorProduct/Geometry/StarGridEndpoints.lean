/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.StarGrid

/-!
# Sharpness of the finite grid for two endpoint requests

With arbitrary real budgets, the minimum uniform increase and the best
grid score can both be evaluated exactly. The only rounding loss comes
from the parity of the grid mass when neither endpoint alone suffices
to determine the optimum.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {I : Type u} {F : Type w} [Fintype I] [Field F]
    {f : RingHom (Classes.{u, max v u, w} I F) NNReal}
    {g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal}

open Classical in
/-- Each request gives weight one to its own endpoint and zero elsewhere. -/
def endpointRequests (p q : I) (j : Bool) (i : I) : Nat :=
  if i = (if j then q else p) then 1 else 0

private theorem unit_cost (g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal)
    (p q : I) (j : Bool) :
    starCost g (endpointRequests p q j) =
      wireDist g 1 none (some (if j then q else p)) := by
  classical
  simp [starCost, endpointRequests, apply_ite Nat.cast, ite_mul]

private theorem symm_wire {S : Type u} [Fintype S]
    (h : RingHom (Classes.{u, max v u, w} S F) NNReal) (i j : S) :
    wireDist h 1 i j = wireDist h 1 j i :=
  congrArg (labelPrice h 1) (funext (fun _ => propext or_comm))

private theorem nonneg_wire {S : Type u} [Fintype S]
    (h : RingHom (Classes.{u, max v u, w} S F) NNReal) (hh : Monotone h) (i j : S) :
    0 <= wireDist h 1 i j :=
  (labelPrice_bounds h hh zero_le_one (fun s => Or (s = i) (s = j)) i (Or.inl rfl)).1

private theorem old_le_sum (hg : Monotone g)
    (old : forall a, g (regroup some a) = f a) (p q : I) :
    wireDist f 1 p q <= wireDist g 1 none (some p) + wireDist g 1 none (some q) := by
  rw [<- wire_of_extension some f g hg old 1 p q, symm_wire g none (some p)]
  exact wireDist_triangle g hg zero_le_one _ _ _

/-- Triangle inequality gives the sharp spread for two unit requests. -/
theorem endpoint_spread (p q : I) :
    StarSpread f (endpointRequests p q) (wireDist f 1 p q) := by
  intro g hg old j k
  rw [unit_cost, unit_cost, <- wire_of_extension some f g hg old 1 p q]
  have tri (x y : I) := wireDist_triangle g hg zero_le_one none (some x) (some y)
  have pos := nonneg_wire g hg (some p) (some q)
  cases j <;> cases k <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  next => exact (sub_self _).le.trans pos
  next =>
    rw [symm_wire g (some p) (some q)]
    exact sub_le_iff_le_add'.mpr (tri q p)
  next => exact sub_le_iff_le_add'.mpr (tri p q)
  next => exact (sub_self _).le.trans pos

/-- A two-endpoint extension is feasible precisely when both allowances
    are nonnegative and cover the old distance together. -/
theorem endpoint_center_iff (hf : Monotone f) (p q : I) (r : Bool -> Real) :
    HasStarCenter f (endpointRequests p q) r <->
      And (0 <= r false) (And (0 <= r true) (wireDist f 1 p q <= r false + r true)) := by
  constructor
  case mp =>
    intro e
    have h (j : Bool) : wireDist e.choose 1 none (some (if j then q else p)) <= r j :=
      (unit_cost e.choose p q j).ge.trans (e.choose_spec.2.2 j)
    have l : wireDist e.choose 1 none (some p) <= r false := h false
    have u : wireDist e.choose 1 none (some q) <= r true := h true
    exact And.intro ((nonneg_wire _ e.choose_spec.1 _ _).trans l)
      (And.intro ((nonneg_wire _ e.choose_spec.1 _ _).trans u)
        ((old_le_sum e.choose_spec.1 e.choose_spec.2.1 p q).trans (add_le_add l u)))
  case mpr =>
    intro h
    let d := wireDist f 1 p q
    let a := min d (r false)
    have le : a <= d := min_le_left _ _
    have ha : 0 <= a := le_min (nonneg_wire _ hf p q) h.1
    have b : d - a <= r true := by
      apply sub_le_comm.mp
      exact le_min (sub_le_self _ h.2.1) (sub_le_iff_le_add.mpr h.2.2)
    have e := exists_extension_lengths f hf p q zero_le_one ha (sub_nonneg.mpr le)
      (by unfold d; ring)
    refine Exists.intro e.choose (And.intro e.choose_spec.1 (And.intro e.choose_spec.2.1 ?_))
    intro j
    rw [unit_cost]
    cases j
    case false =>
      rw [symm_wire]
      exact e.choose_spec.2.2.1.le.trans (min_le_right _ _)
    case true => exact e.choose_spec.2.2.2.le.trans b

/-- The least uniform increase is the largest of the two individual
    deficits and the deficit of a balanced pair. -/
theorem endpoint_minimax (hf : Monotone f) (p q : I) (r : Bool -> Real) :
    sSup (starDeficits f (endpointRequests p q) r) =
      max (max (-r false) (-r true)) ((wireDist f 1 p q - r false - r true) / 2) := by
  let : Nonempty I := Nonempty.intro p
  have h := star_minimax hf (endpointRequests p q) r
  apply le_antisymm
  next =>
    apply h.2
    apply (endpoint_center_iff hf p q _).mpr
    have a := le_max_left (max (-r false) (-r true)) ((wireDist f 1 p q - r false - r true) / 2)
    have b := le_max_right (max (-r false) (-r true)) ((wireDist f 1 p q - r false - r true) / 2)
    exact And.intro (by linarith only [(le_max_left _ _).trans a])
      (And.intro (by linarith only [(le_max_right _ _).trans a]) (by linarith only [b]))
  next =>
    have v := (endpoint_center_iff hf p q _).mp h.1
    exact max_le (max_le (by linarith only [v.1]) (by linarith only [v.2.1]))
      (by linarith only [v.2.2])

private theorem two_sum {M : Type*} [AddCommMonoid M] (b : Bool -> M) :
    Finset.univ.sum b = b false + b true := by
  rw [Fintype.sum_bool]
  ac_rfl

private theorem cost_two (g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal)
    (p q : I) (b : Bool -> Nat) :
    starCost g (gridProfile (endpointRequests p q) b) =
      (b false : Real)*wireDist g 1 none (some p) +
      (b true : Real)*wireDist g 1 none (some q) := by
  classical
  rw [add_comm ((b false : Real)*_)]
  simp [starCost, gridProfile, endpointRequests, apply_ite Nat.cast, mul_ite,
    ite_mul, add_mul, Finset.sum_add_distrib]

/-- The smaller multiplicity pays the full distance. A center placed at
    a more frequent endpoint attains the lower bound. -/
theorem endpoint_capacity (hf : Monotone f) (p q : I) (b : Bool -> Nat) :
    gridCapacity f (endpointRequests p q) b =
      (min (b false) (b true) : Nat) * wireDist f 1 p q := by
  let : Nonempty I := Nonempty.intro p
  have h := weighted_star_minimum f hf (gridProfile (endpointRequests p q) b)
  let d := wireDist f 1 p q
  have hd := nonneg_wire _ hf p q
  have upper (x y : Real) (hx : 0 <= x) (hy : 0 <= y) (eq : x+y=d) :
      gridCapacity f (endpointRequests p q) b <= (b false : Real)*x + (b true : Real)*y := by
    have e := exists_extension_lengths f hf p q zero_le_one hx hy eq
    have le : gridCapacity f (endpointRequests p q) b <=
        starCost e.choose (gridProfile (endpointRequests p q) b) :=
      h.2 (Exists.intro e.choose (And.intro e.choose_spec.1 (And.intro e.choose_spec.2.1 rfl)))
    rw [cost_two, symm_wire _ none (some p), e.choose_spec.2.2.1, e.choose_spec.2.2.2] at le
    exact le
  apply le_antisymm
  next =>
    rcases le_total (b false) (b true) with l | r
    case inl =>
      rw [min_eq_left l]
      simpa only [mul_zero, add_zero] using upper d 0 hd le_rfl (add_zero _)
    case inr =>
      rw [min_eq_right r]
      simpa only [mul_zero, zero_add] using upper 0 d le_rfl hd (zero_add _)
  next =>
    have e := h.1
    have eq : gridCapacity f (endpointRequests p q) b =
        starCost e.choose (gridProfile (endpointRequests p q) b) := e.choose_spec.2.2
    rw [eq, cost_two]
    have tri := old_le_sum e.choose_spec.1 e.choose_spec.2.1 p q
    apply le_trans (mul_le_mul_of_nonneg_left tri (Nat.cast_nonneg _))
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _))
        (nonneg_wire _ e.choose_spec.1 _ _))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _))
        (nonneg_wire _ e.choose_spec.1 _ _))

/-- Larger of the two shifts required by the individual endpoints. -/
def endpointBase (r : Bool -> Real) : Real := max (-r false) (-r true)

/-- Remaining distance to be paid by a pair after the individual shifts. -/
def endpointExtra (d : Real) (r : Bool -> Real) : Real :=
  max (d - r false - r true - 2 * endpointBase r) 0

private theorem pair_bound (d : Real) (r : Bool -> Real) {a b N : Nat} (h : a + b = N) :
    (min a b : Nat) * d - (a * r false + b * r true) <=
      N * endpointBase r + ((N / 2 : Nat) : Real) * endpointExtra d r := by
  let m := min a b
  have ma : (m : Real) <= a := Nat.cast_le.mpr (min_le_left _ _)
  have mb : (m : Real) <= b := Nat.cast_le.mpr (min_le_right _ _)
  have mk : (m : Real) <= ((N / 2 : Nat) : Real) := Nat.cast_le.mpr (by unfold m; omega)
  have sa : -r false <= endpointBase r := le_max_left _ _
  have sb : -r true <= endpointBase r := le_max_right _ _
  have e : d - r false - r true - 2 * endpointBase r <= endpointExtra d r := le_max_left _ _
  have z : 0 <= endpointExtra d r := le_max_right _ _
  have sum : ((a : Real) + b) * endpointBase r = N * endpointBase r := by
    rw [<- Nat.cast_add, h]
  change (m : Real) * d - _ <= _
  linarith only [sum, mul_le_mul_of_nonneg_left sa (sub_nonneg.mpr ma),
    mul_le_mul_of_nonneg_left sb (sub_nonneg.mpr mb),
    mul_le_mul_of_nonneg_left e (Nat.cast_nonneg m), mul_le_mul_of_nonneg_right mk z]

private theorem pair_attained (d : Real) (r : Bool -> Real) (N : Nat) :
    Exists fun a : Nat => Exists fun b : Nat =>
      And (a+b=N) ((min a b : Nat) * d - (a * r false + b * r true) =
        N * endpointBase r + ((N / 2 : Nat) : Real) * endpointExtra d r) := by
  let t := d - r false - r true - 2 * endpointBase r
  have k : Exists fun j : Nat => And (j <= N/2)
      ((j : Real)*t = ((N / 2 : Nat) : Real) * endpointExtra d r) := by
    rcases le_total 0 t with l | u
    case inl =>
      refine Exists.intro (N/2) (And.intro le_rfl ?_)
      unfold endpointExtra
      rw [max_eq_left l]
    case inr =>
      refine Exists.intro 0 (And.intro (Nat.zero_le _) ?_)
      unfold endpointExtra
      rw [max_eq_right u, Nat.cast_zero, zero_mul, mul_zero]
  let j := k.choose
  have le : j <= N/2 := k.choose_spec.1
  have eq : (j : Real)*(d - r false - r true - 2 * endpointBase r) =
      ((N / 2 : Nat) : Real) * endpointExtra d r := k.choose_spec.2
  have cast : ((N-j : Nat) : Real) = (N : Real) - j := Nat.cast_sub (by omega)
  rcases le_total (-r false) (-r true) with l | u
  case inl =>
    refine Exists.intro j (Exists.intro (N-j) (And.intro (by omega) ?_))
    rw [min_eq_left (by omega : j <= N-j), cast]
    have e : endpointBase r = -r true := max_eq_right l
    rw [e] at eq
    rw [e]
    linarith only [eq]
  case inr =>
    refine Exists.intro (N-j) (Exists.intro j (And.intro (by omega) ?_))
    rw [min_eq_right (by omega : j <= N-j), cast]
    have e : endpointBase r = -r false := max_eq_left u
    rw [e] at eq
    rw [e]
    linarith only [eq]

/-- Exact score at every positive denominator and any pair of budgets.
    The division inside the cast is natural number division. -/
theorem endpoint_grid (hf : Monotone f) (p q : I) (r : Bool -> Real)
    {N : Nat} (hN : 0 < N) :
    gridBest r N (gridCapacity f (endpointRequests p q)) =
      (N * endpointBase r + ((N / 2 : Nat) : Real) * endpointExtra (wireDist f 1 p q) r) /
        (N : Real) := by
  have h := gridBest_spec r N (gridCapacity f (endpointRequests p q))
  apply le_antisymm
  next =>
    have e := h.1
    have hb := e.choose_spec.1
    rw [two_sum] at hb
    rw [e.choose_spec.2, gridScore, endpoint_capacity hf, gridBudget, two_sum]
    exact div_le_div_of_nonneg_right (pair_bound _ _ hb) (Nat.cast_pos.mpr hN).le
  next =>
    have e := pair_attained (wireDist f 1 p q) r N
    let b := fun j : Bool => if j then e.choose_spec.choose else e.choose
    apply h.2
    refine Exists.intro b (And.intro ?_ ?_)
    next =>
      rw [two_sum]
      exact e.choose_spec.choose_spec.1
    next =>
      rw [gridScore, endpoint_capacity hf, gridBudget, two_sum]
      exact congrArg (fun x : Real => x / (N : Real)) e.choose_spec.choose_spec.2.symm

private theorem extra_eq (d : Real) (r : Bool -> Real) :
    endpointExtra d r = max (d - abs (r false - r true)) 0 := by
  unfold endpointExtra endpointBase
  rcases le_total (r false) (r true) with l | u
  case inl =>
    rw [max_eq_left (neg_le_neg l), abs_of_nonpos (sub_nonpos.mpr l)]
    congr 1
    ring
  case inr =>
    rw [max_eq_right (neg_le_neg u), abs_of_nonneg (sub_nonneg.mpr u)]
    congr 1
    ring

private theorem max_eq_base (d : Real) (r : Bool -> Real) :
    max (max (-r false) (-r true)) ((d - r false - r true) / 2) =
      endpointBase r + endpointExtra d r / 2 := by
  change max (endpointBase r) _ = _
  unfold endpointExtra
  rcases le_total (endpointBase r) ((d - r false - r true) / 2) with l | u
  case inl =>
    rw [max_eq_right l, max_eq_left (by linarith only [l] :
      0 <= d - r false - r true - 2 * endpointBase r)]
    ring
  case inr =>
    rw [max_eq_left u, max_eq_right (by linarith only [u] :
      d - r false - r true - 2 * endpointBase r <= 0)]
    ring

/-- The full parity loss with arbitrary offsets. It vanishes at even N
    and whenever the difference of the budgets covers the distance. -/
theorem endpoint_grid_gap (hf : Monotone f) (p q : I) (r : Bool -> Real)
    {N : Nat} (hN : 0 < N) :
    sSup (starDeficits f (endpointRequests p q) r) -
      gridBest r N (gridCapacity f (endpointRequests p q)) =
    ((N % 2 : Nat) : Real) * max (wireDist f 1 p q - abs (r false - r true)) 0 / (2 * N) := by
  rw [endpoint_minimax hf, max_eq_base, endpoint_grid hf p q r hN, <- extra_eq]
  have pos : (0 : Real) < N := Nat.cast_pos.mpr hN
  have den : 0 < 2 * (N : Real) := by linarith only [pos]
  have mass : ((N % 2 : Nat) : Real) + 2 * ((N / 2 : Nat) : Real) = N := by
    exact_mod_cast Nat.mod_add_div N 2
  let e := endpointExtra (wireDist f 1 p q) r
  let t := N * endpointBase r + ((N / 2 : Nat) : Real) * e
  have cancel : t / N * N = t := ((div_eq_iff pos.ne').mp rfl).symm
  apply (eq_div_iff den.ne').mpr
  change (endpointBase r + e/2 - t/N) * _ = _ * e
  have u := congrArg (fun x : Real => x * e) mass
  unfold t at cancel
  unfold t
  linarith only [u, cancel]

/-- Equal zero budgets and odd grid size attain the two-request
    rounding allowance at the distance spread. -/
theorem endpoint_grid_sharp (hf : Monotone f) (p q : I) (k : Nat) :
    sSup (starDeficits f (endpointRequests p q) 0) -
      gridBest 0 (2*k+1) (gridCapacity f (endpointRequests p q)) =
    wireDist f 1 p q * Fintype.card Bool / (4 * ((2*k+1 : Nat) : Real)) := by
  rw [endpoint_grid_gap hf p q 0 (Nat.succ_pos (2*k)),
    show (2*k+1)%2 = 1 by omega]
  simp only [Pi.zero_apply, sub_zero, abs_zero, max_eq_left (nonneg_wire f hf p q),
    Nat.cast_one, one_mul, Fintype.card_bool, Nat.cast_ofNat]
  have pos : (0 : Real) < ((2*k+1 : Nat) : Real) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [div_eq_div_iff (by linarith only [pos]) (by linarith only [pos])]
  ring

/-- The sharp case is realized over every field on the two-site space.
    One point witnesses equality at all odd denominators. -/
theorem exists_sharp_endpoint_grid (F : Type w) [Field F] :
    Exists fun h : RingHom (Classes.{0, v, w} Bool F) NNReal =>
      And (Monotone h) (And (StarSpread h (endpointRequests false true) 1)
        (forall k : Nat, sSup (starDeficits h (endpointRequests false true) 0) -
          gridBest 0 (2*k+1) (gridCapacity h (endpointRequests false true)) =
            1 / (2 * ((2*k+1 : Nat) : Real)))) := by
  have e : Exists fun h : RingHom (Classes.{0, v, w} Bool F) NNReal => Monotone h :=
    exists_point_iff_sites_and_scalars.mpr (And.intro inferInstance inferInstance)
  have d : wireDist e.choose 1 false true = 1 := by
    have full : (fun i : Bool => Or (i = false) (i = true)) = (fun _ => True) := by
      funext i
      cases i <;> simp
    rw [wireDist, full, labelPrice_all]
  refine Exists.intro e.choose (And.intro e.choose_spec (And.intro ?_ ?_))
  next =>
    have s := endpoint_spread (f := e.choose) false true
    rw [d] at s
    exact s
  next =>
    intro k
    rw [endpoint_grid_gap e.choose_spec false true 0 (Nat.succ_pos (2*k)), d,
      show (2*k+1)%2 = 1 by omega]
    simp

end TensorGeometry.Classes

end
