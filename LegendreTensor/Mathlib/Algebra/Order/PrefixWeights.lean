/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

/-!
# Prefix bounds and decreasing weights

All signed prefix sums are nonpositive exactly when every nonnegative
decreasing integer weight gives a nonpositive sum.
-/

set_option autoImplicit false

namespace PrefixWeights

/- A simultaneous upper certificate for all nonnegative decreasing
   weights. Rows are (signed excess over budget, weight), ordered by
   increasing size of the cofactor block. -/
/-- A signed excess and its weight. -/
abbrev Row := Prod Int Int

/-- Each additional row decreases the weight weakly and preserves the prefix bound. -/
def valid : Int -> Int -> List Row -> Prop
  | _, _, [] => True
  | s, u, (d,w)::rs => 0 <= w /\ w <= u /\ s+d <= 0 /\ valid (s+d) w rs

/-- The weighted sum of the rows. -/
def total : List Row -> Int
  | [] => 0
  | (d,w)::rs => d*w + total rs

/-- A nonpositive starting sum and all prefix bounds control the weighted total. -/
theorem prefixDual (rs : List Row) (s u : Int) (hs : s <= 0) (hu : 0 <= u)
    (h : valid s u rs) : s*u + total rs <= 0 := by
  induction rs generalizing s u with
  | nil =>
    simp only [total, Int.add_zero]
    exact Int.mul_nonpos_of_nonpos_of_nonneg hs hu
  | cons row rs ih =>
    cases row with
    | mk d w =>
      have a := ih (s+d) w h.2.2.1 h.1 h.2.2.2
      have hw : w <= u := h.2.1
      have b := Int.mul_nonneg (show 0 <= -s by omega) (show 0 <= u-w by omega)
      simp only [total]
      grind

/-- Nonnegative decreasing weights preserve the zero upper bound. -/
theorem ceiling (rs : List Row) (u : Int) (hu : 0 <= u)
    (h : valid 0 u rs) : total rs <= 0 := by
  simpa using prefixDual rs 0 u (by omega) hu h

/-- The sum of the first given number of terms, stopping at the end of the list. -/
def initialSum : List Int -> Nat -> Int
  | [], _ => 0
  | _::_, 0 => 0
  | d::ds, k+1 => d + initialSum ds k

/-- Pair each entry with its weight at the corresponding index. -/
def rows : List Int -> (Nat -> Int) -> List Row
  | [], _ => []
  | d::ds, w => (d,w 0)::rows ds (fun j => w (j+1))

/-- A nonnegative and weakly decreasing sequence of integer weights. -/
def decreases (w : Nat -> Int) := forall k, 0 <= w k /\ w (k+1) <= w k

/-- Pointwise prefix bounds and decreasing weights give a valid list of rows. -/
theorem assemble (ds : List Int) (w : Nat -> Int) (s u : Int)
    (h : forall k, s + initialSum ds k <= 0) (hw : decreases w) (hu : w 0 <= u) :
    valid s u (rows ds w) := by
  induction ds generalizing w s u with
  | nil => exact True.intro
  | cons d ds ih =>
    have h1 := h 1
    have h0 : initialSum ds 0 = 0 := by cases ds <;> rfl
    change s + (d + initialSum ds 0) <= 0 at h1
    refine And.intro (hw 0).1 (And.intro hu (And.intro (by omega) ?_))
    apply ih (fun j => w (j+1)) (s+d) (w 0)
    . intro k
      have hk := h (k+1)
      rw [initialSum] at hk
      omega
    . exact fun k => hw (k+1)
    . exact (hw 0).2

/-- The indicator of a finite initial segment. -/
def initial (k i : Nat) : Int := if i < k then 1 else 0

/-- Initial segment weights recover the corresponding prefix sum. -/
theorem initialPrice (ds : List Int) (k : Nat) :
    total (rows ds (initial k)) = initialSum ds k := by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih =>
    cases k with
    | zero =>
      have e : (fun j => initial 0 (j+1)) = initial 0 := by funext j; rfl
      rw [rows, total, e, ih]
      have h0 : initialSum ds 0 = 0 := by cases ds <;> rfl
      rw [h0]
      simp [initialSum, initial]
    | succ k =>
      have e : (fun j => initial (k+1) (j+1)) = initial k := by
        funext j
        simp [initial]
      rw [rows, total, e, ih]
      simp [initialSum, initial]

/-- All decreasing weight tests together are equivalent to the prefix bounds. -/
theorem completeDual (ds : List Int) :
    (forall k, initialSum ds k <= 0) <->
      (forall w, decreases w -> total (rows ds w) <= 0) := by
  constructor
  . intro h w hw
    exact ceiling _ (w 0) (hw 0).1
      (assemble ds w 0 (w 0) (by intro k; simpa using h k) hw (by omega))
  . intro h k
    rw [<- initialPrice]
    apply h
    intro i
    unfold initial
    grind

end PrefixWeights
