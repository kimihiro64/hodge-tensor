/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring.Basic

/-!
# The eleven sites of the exchange

Use thirds on one horizontal side and sixths on the other. The
height makes a diagonal longer than a side by exactly two divided
by the bit count. The two types of slants have horizontal projections
of one third and one sixth.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

/-- Four controller positions and seven positions on the external path. -/
abbrev ExchangeSites := Sum (Fin 4) (Fin 7)

/-- Height of the rectangle at a positive message size. -/
def exchangeHeight (n : Real) := Real.sqrt (4 * (n + 1)) / n

private def xy (a b : Real) : EuclideanSpace Real (Fin 2) :=
  WithLp.toLp 2 ![a,b]

/-- The odd external positions are the three tables. -/
def exchangeRectangle (n : Real) : ExchangeSites -> EuclideanSpace Real (Fin 2) :=
  Sum.elim (fun i => xy (i.val / 3) (exchangeHeight n)) (fun i => xy (i.val / 6) 0)

private theorem xy_sq (a b c d : Real) :
    dist (xy a b) (xy c d) ^ 2 = (a-c)^2 + (b-d)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  change dist a c ^ 2 + dist b d ^ 2 = _
  rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem xy_same (a b u : Real) : dist (xy a u) (xy b u) = abs (a-b) := by
  have h := xy_sq a u b u
  rw [sub_self, zero_pow (by decide : Not (2 = 0)), add_zero] at h
  exact (Real.sqrt_sq dist_nonneg).symm.trans ((congrArg Real.sqrt h).trans (Real.sqrt_sq_eq_abs _))

theorem rectangle_top (n : Real) (i j : Fin 4) :
    dist (exchangeRectangle n (Sum.inl i)) (exchangeRectangle n (Sum.inl j)) =
      abs ((i.val:Real)/3 - j.val/3) :=
  xy_same _ _ _

theorem rectangle_bottom (n : Real) (i j : Fin 7) :
    dist (exchangeRectangle n (Sum.inr i)) (exchangeRectangle n (Sum.inr j)) =
      abs ((i.val:Real)/6 - j.val/6) :=
  xy_same _ _ _

/-- A single formula covers the vertical, diagonal and both slanted wires. -/
theorem rectangle_mixed {n : Real} (hn : 0 < n) (i : Fin 4) (j : Fin 7) :
    n^2 * dist (exchangeRectangle n (Sum.inl i)) (exchangeRectangle n (Sum.inr j)) ^ 2 =
      n^2 * ((i.val:Real)/3 - j.val/6)^2 + 4*(n+1) := by
  change n^2 * dist (xy (i.val/3) (exchangeHeight n)) (xy (j.val/6) 0) ^ 2 = _
  rw [xy_sq, sub_zero, exchangeHeight, div_pow, Real.sq_sqrt (by positivity), mul_add,
    mul_comm (n^2) (_ / _), div_mul_cancel_of_imp (fun h => (pow_ne_zero 2 hn.ne' h).elim)]

theorem rectangle_height {n : Real} (hn : 12 <= n) :
    dist (exchangeRectangle n (Sum.inl 3)) (exchangeRectangle n (Sum.inr 6)) <= 1 := by
  have e := rectangle_mixed (by linarith : 0 < n) 3 6
  norm_num at e
  apply le_of_mul_le_mul_left _ (by linarith : 0 < n)
  rw [mul_one]
  rw [<- mul_pow] at e
  apply le_of_sq_le_sq _ (by linarith)
  nlinarith [sq_nonneg (n-12)]

private theorem diagonal_exact {n d : Real} (hn : 0 < n) (hd : 0 <= d)
    (sq : n^2*d^2 = n^2 + 4*(n+1)) : n*d = n+2 := by
  have h : (n*d)^2 = (n+2)^2 := by rw [mul_pow, sq]; ring
  exact (Real.sqrt_sq (mul_nonneg hn.le hd)).symm.trans
    ((congrArg Real.sqrt h).trans (Real.sqrt_sq (by positivity)))

/-- The specified diagonals each give two units of excess. -/
theorem rectangle_diagonals {n : Real} (hn : 0 < n) :
    n * dist (exchangeRectangle n (Sum.inl 3)) (exchangeRectangle n (Sum.inr 0)) = n+2 /\
    n * dist (exchangeRectangle n (Sum.inl 0)) (exchangeRectangle n (Sum.inr 6)) = n+2 := by
  constructor
  next =>
    apply diagonal_exact hn dist_nonneg
    have e := rectangle_mixed hn 3 0
    norm_num at e
    exact e
  next =>
    apply diagonal_exact hn dist_nonneg
    have e := rectangle_mixed hn 0 6
    norm_num at e
    exact e

/-- Each short wire contributes at most thirteen divided by the
message size on top of its horizontal length. -/
theorem rectangle_short {n : Real} (hn : 12 <= n) (i : Fin 4) (j : Fin 7)
    (h : ((i.val:Real)/3 - j.val/6)^2 = 1/36) :
    n * (dist (exchangeRectangle n (Sum.inl i)) (exchangeRectangle n (Sum.inr j)) - 1/6)
      <= 13 := by
  have e := rectangle_mixed (by linarith : 0 < n) i j
  rw [h, <- mul_pow] at e
  let d := dist (exchangeRectangle n (Sum.inl i)) (exchangeRectangle n (Sum.inr j))
  have le : n*d <= n/6+13 := by
    change (n*d)^2 = _ at e
    apply le_of_sq_le_sq _ (by linarith)
    nlinarith only [e, hn]
  unfold d at le
  linarith only [le]

end
end TensorGeometry.Classes
