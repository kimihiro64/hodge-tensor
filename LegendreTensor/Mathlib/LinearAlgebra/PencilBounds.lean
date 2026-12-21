/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic

/-!
# Bounds for two integral intersection forms

In each form the height coordinate z has two upper bounds. Using
just the first one gives an indefinite polynomial. The second one
comes from comparing a different pencil with the same polarization.
We use both inequalities with a weight depending on one component.

The variables o,a,b,c are the central component and its neighbours.
The two long arms continue through p,q. In E6 the third arm ends at r.
In E7 the long arms end at r,s. The parameter t is a section degree.
The variable g in E6 is the degree on a component of a second fibre.
All hypotheses below are numerical.
-/

set_option autoImplicit false

namespace PencilBounds

/-- Polynomial lower estimate for the E6 and A1 intersection form.
The last two terms retain the second inequality on the section. -/
def sixScore (o a b c p q r t g : Int) : Int :=
  let d := 3 * o + 2 * a + 2 * b + 2 * c + p + q + r
  let w :=
    o * (18 * o + 9 * a + 12 * b + 12 * c + 6 * q + 6 * r) +
    a * (9 * o + 6 * a + 6 * b + 6 * c + 3 * q + 3 * r) +
    b * (12 * o + 6 * a + 10 * b + 8 * c + 5 * q + 4 * r) +
    c * (12 * o + 6 * a + 8 * b + 10 * c + 4 * q + 5 * r) +
    q * (6 * o + 3 * a + 5 * b + 4 * c + 4 * q + 2 * r) +
    r * (6 * o + 3 * a + 4 * b + 5 * c + 2 * q + 4 * r)
  let a0 := 12 * d - 2 * (6 * o + 3 * a + 5 * b + 4 * c + 4 * q + 2 * r) - 3 * g
  let b0 := a0 + 6 * (2 * t + 4 * o + 3 * a + 3 * b + 2 * c + 2 * p + 2 * q - d)
  156 * d ^ 2 + 156 * t * d - 26 * w - 39 * g ^ 2 - (a0 ^ 2 - 2 * r * (a0 - b0))

/-- After shifting each positive coordinate by one, the excess has
nonnegative coefficients. -/
theorem six_lower {o a b c p q r t : Int}
    (ho : 1 <= o) (ha : 1 <= a) (hb : 1 <= b) (hc : 1 <= c)
    (hp : 1 <= p) (hq : 1 <= q) (hr : 1 <= r) (ht : 1 <= t) :
    8964 <= sixScore o a b c p q r t 0 := by
  have ho0 : 0 <= o - 1 := by omega
  have ha0 : 0 <= a - 1 := by omega
  have hb0 : 0 <= b - 1 := by omega
  have hc0 : 0 <= c - 1 := by omega
  have hp0 : 0 <= p - 1 := by omega
  have hq0 : 0 <= q - 1 := by omega
  have hr0 : 0 <= r - 1 := by omega
  have ht0 : 0 <= t - 1 := by omega
  rw [show sixScore o a b c p q r t 0 =
      8964 + ((o - 1) * (3804 + 360 * (o - 1) + 540 * (a - 1) + 576 * (b - 1) + 480 * (c - 1) +
        360 * (p - 1) + 432 * (q - 1) + 228 * (r - 1) + 468 * (t - 1)) +
      (a - 1) * (2616 + 144 * (a - 1) + 432 * (b - 1) + 360 * (c - 1) + 192 * (p - 1) +
        324 * (q - 1) + 168 * (r - 1) + 312 * (t - 1)) +
      (b - 1) * (2760 + 168 * (b - 1) + 384 * (c - 1) + 288 * (p - 1) + 252 * (q - 1) +
        180 * (r - 1) + 312 * (t - 1)) +
      (c - 1) * (2388 + 108 * (c - 1) + 240 * (p - 1) + 288 * (q - 1) + 108 * (r - 1) +
        312 * (t - 1)) +
      (p - 1) * (1584 + 12 * (p - 1) + 216 * (q - 1) + 108 * (r - 1) + 156 * (t - 1)) +
      (q - 1) * (1872 + 36 * (q - 1) + 132 * (r - 1) + 156 * (t - 1)) +
      (r - 1) * (1056 + 132 * (t - 1)) +
      (t - 1) * (1848)) by
    unfold sixScore
    ring1]
  exact le_add_of_nonneg_right (by positivity)

/-- Concavity in g and reversal of the first two arms reduce the
two endpoints to the same expansion. -/
theorem six_interval {o a b c p q r t g d : Int}
    (ho : 1 <= o) (ha : 1 <= a) (hb : 1 <= b) (hc : 1 <= c)
    (hp : 1 <= p) (hq : 1 <= q) (hr : 1 <= r) (ht : 1 <= t)
    (hd : d = 3 * o + 2 * a + 2 * b + 2 * c + p + q + r)
    (hg : 0 <= g) (hgd : g <= d) :
    8964 <= sixScore o a b c p q r t g := by
  let u := 12 * d - 2 * (6 * o + 3 * a + 5 * b + 4 * c + 4 * q + 2 * r)
  by_cases test : 8 * g <= u
  next =>
    have pos := Int.mul_nonneg (show 0 <= 6 * g by omega)
      (show 0 <= u - 8 * g by omega)
    apply le_trans (six_lower ho ha hb hc hp hq hr ht)
    apply sub_nonneg.mp
    rw [show sixScore o a b c p q r t g - sixScore o a b c p q r t 0 =
        6 * g * (u - 8 * g) by unfold sixScore u; rw [hd]; ring1]
    exact pos
  next =>
    have pos := Int.mul_nonneg (show 0 <= 6 * (d - g) by omega)
      (show 0 <= 8 * (d + g) - u by omega)
    apply le_trans (six_lower ho hb ha hc hq hp hr ht)
    apply sub_nonneg.mp
    rw [show sixScore o a b c p q r t g - sixScore o b a c q p r t 0 =
        6 * (d - g) * (8 * (d + g) - u) by unfold sixScore u; rw [hd]; ring1]
    exact pos

/-- The scaled E6 form with an additional A1 summand. Here w uses
three times the inverse Cartan matrix and z has scale six. -/
theorem six_bound {o a b c p q r t g d w a0 b0 z n : Int}
    (ho : 1 <= o) (ha : 1 <= a) (hb : 1 <= b) (hc : 1 <= c)
    (hp : 1 <= p) (hq : 1 <= q) (hr : 1 <= r) (ht : 1 <= t)
    (hd : d = 3 * o + 2 * a + 2 * b + 2 * c + p + q + r)
    (hg : 0 <= g) (hgd : g <= d)
    (hw : w =
      o * (18 * o + 9 * a + 12 * b + 12 * c + 6 * q + 6 * r) +
      a * (9 * o + 6 * a + 6 * b + 6 * c + 3 * q + 3 * r) +
      b * (12 * o + 6 * a + 10 * b + 8 * c + 5 * q + 4 * r) +
      c * (12 * o + 6 * a + 8 * b + 10 * c + 4 * q + 5 * r) +
      q * (6 * o + 3 * a + 5 * b + 4 * c + 4 * q + 2 * r) +
      r * (6 * o + 3 * a + 4 * b + 5 * c + 2 * q + 4 * r))
    (hA : a0 = 12 * d - 2 * (6 * o + 3 * a + 5 * b + 4 * c + 4 * q + 2 * r) - 3 * g)
    (hB : b0 = a0 + 6 * (2 * t + 4 * o + 3 * a + 3 * b + 2 * c + 2 * p + 2 * q - d))
    (hz : 0 <= z) (hza : z <= a0) (hzb : z <= b0)
    (hn : 78 * n = 156 * d ^ 2 + 156 * t * d - 26 * w - 39 * g ^ 2 - z ^ 2) :
    115 <= n := by
  have h := six_interval ho ha hb hc hp hq hr ht hd hg hgd
  have form : 8964 <= 156 * d ^ 2 + 156 * t * d - 26 * w - 39 * g ^ 2 -
      (a0 ^ 2 - 2 * r * (a0 - b0)) := by
    rw [hB, hA, hw, hd]
    exact h
  have h1 := Int.mul_nonneg (show 0 <= a0 - z by omega)
    (show 0 <= a0 + z - 2 * r by omega)
  have h2 := Int.mul_nonneg (show 0 <= 2 * r by omega) (show 0 <= b0 - z by omega)
  have extra := Int.add_nonneg h1 h2
  rw [show (a0 - z) * (a0 + z - 2 * r) + 2 * r * (b0 - z) =
      a0 ^ 2 - 2 * r * (a0 - b0) - z ^ 2 by ring1] at extra
  omega

/-- Polynomial lower estimate for the E7 intersection form.
The last two terms retain the second inequality on the section. -/
def sevenScore (o a b c p q r s t : Int) : Int :=
  let d := 4 * o + 3 * a + 3 * b + 2 * c + 2 * p + 2 * q + r + s
  let w :=
    o * (24 * o + 16 * a + 18 * b + 12 * c + 8 * p + 12 * q + 6 * s) +
    a * (16 * o + 12 * a + 12 * b + 8 * c + 6 * p + 8 * q + 4 * s) +
    b * (18 * o + 12 * a + 15 * b + 9 * c + 6 * p + 10 * q + 5 * s) +
    c * (12 * o + 8 * a + 9 * b + 7 * c + 4 * p + 6 * q + 3 * s) +
    p * (8 * o + 6 * a + 6 * b + 4 * c + 4 * p + 4 * q + 2 * s) +
    q * (12 * o + 8 * a + 10 * b + 6 * c + 4 * p + 8 * q + 4 * s) +
    s * (6 * o + 4 * a + 5 * b + 3 * c + 2 * p + 4 * q + 3 * s)
  let a0 := 8 * d - (6 * o + 4 * a + 5 * b + 3 * c + 2 * p + 4 * q + 3 * s)
  let b0 := a0 + 2 * (2 * t - d)
  52 * d ^ 2 + 52 * t * d - 13 * w - (a0 * b0 - s * (a0 - b0))

/-- After shifting each positive coordinate by one, the excess has
nonnegative coefficients. -/
theorem seven_lower {o a b c p q r s t : Int}
    (ho : 1 <= o) (ha : 1 <= a) (hb : 1 <= b) (hc : 1 <= c)
    (hp : 1 <= p) (hq : 1 <= q) (hr : 1 <= r) (hs : 1 <= s) (ht : 1 <= t) :
    2684 <= sevenScore o a b c p q r s t := by
  have ho0 : 0 <= o - 1 := by omega
  have ha0 : 0 <= a - 1 := by omega
  have hb0 : 0 <= b - 1 := by omega
  have hc0 : 0 <= c - 1 := by omega
  have hp0 : 0 <= p - 1 := by omega
  have hq0 : 0 <= q - 1 := by omega
  have hr0 : 0 <= r - 1 := by omega
  have hs0 : 0 <= s - 1 := by omega
  have ht0 : 0 <= t - 1 := by omega
  rw [show sevenScore o a b c p q r s t =
      2684 + ((o - 1) * (892 + 52 * (o - 1) + 108 * (a - 1) + 100 * (b - 1) + 52 * (c - 1) +
        112 * (p - 1) + 96 * (q - 1) + 116 * (r - 1) + 100 * (s - 1) + 104 * (t - 1)) +
      (a - 1) * (724 + 32 * (a - 1) + 98 * (b - 1) + 54 * (c - 1) + 72 * (p - 1) +
        88 * (q - 1) + 80 * (r - 1) + 84 * (s - 1) + 76 * (t - 1)) +
      (b - 1) * (692 + 26 * (b - 1) + 50 * (c - 1) + 96 * (p - 1) + 56 * (q - 1) +
        94 * (r - 1) + 66 * (s - 1) + 80 * (t - 1)) +
      (c - 1) * (420 + 56 * (p - 1) + 48 * (q - 1) + 58 * (r - 1) + 50 * (s - 1) + 52 * (t - 1)) +
      (p - 1) * (608 + 16 * (p - 1) + 80 * (q - 1) + 44 * (r - 1) + 68 * (s - 1) + 48 * (t - 1)) +
      (q - 1) * (544 + 8 * (q - 1) + 72 * (r - 1) + 32 * (s - 1) + 56 * (t - 1)) +
      (r - 1) * (544 + 4 * (r - 1) + 52 * (s - 1) + 20 * (t - 1)) +
      (s - 1) * (480 + 28 * (t - 1)) +
      (t - 1) * (464)) by
    unfold sevenScore
    ring1]
  exact le_add_of_nonneg_right (by positivity)

/-- The scaled E7 form. Here w uses twice the inverse Cartan matrix
and z has scale two. -/
theorem seven_bound {o a b c p q r s t d w a0 b0 z n : Int}
    (ho : 1 <= o) (ha : 1 <= a) (hb : 1 <= b) (hc : 1 <= c)
    (hp : 1 <= p) (hq : 1 <= q) (hr : 1 <= r) (hs : 1 <= s) (ht : 1 <= t)
    (hd : d = 4 * o + 3 * a + 3 * b + 2 * c + 2 * p + 2 * q + r + s)
    (hw : w =
      o * (24 * o + 16 * a + 18 * b + 12 * c + 8 * p + 12 * q + 6 * s) +
      a * (16 * o + 12 * a + 12 * b + 8 * c + 6 * p + 8 * q + 4 * s) +
      b * (18 * o + 12 * a + 15 * b + 9 * c + 6 * p + 10 * q + 5 * s) +
      c * (12 * o + 8 * a + 9 * b + 7 * c + 4 * p + 6 * q + 3 * s) +
      p * (8 * o + 6 * a + 6 * b + 4 * c + 4 * p + 4 * q + 2 * s) +
      q * (12 * o + 8 * a + 10 * b + 6 * c + 4 * p + 8 * q + 4 * s) +
      s * (6 * o + 4 * a + 5 * b + 3 * c + 2 * p + 4 * q + 3 * s))
    (hA : a0 = 8 * d - (6 * o + 4 * a + 5 * b + 3 * c + 2 * p + 4 * q + 3 * s))
    (hB : b0 = a0 + 2 * (2 * t - d))
    (hz : 0 <= z) (hza : z <= a0) (hzb : z <= b0)
    (hn : 26 * n = 52 * d ^ 2 + 52 * t * d - 13 * w - z ^ 2) :
    104 <= n := by
  have form : 2684 <= 52 * d ^ 2 + 52 * t * d - 13 * w -
      (a0 * b0 - s * (a0 - b0)) := by
    rw [hB, hA, hw, hd]
    exact seven_lower ho ha hb hc hp hq hr hs ht
  have h1 := Int.mul_nonneg (show 0 <= a0 - z by omega)
    (show 0 <= b0 - s by omega)
  have h2 := Int.mul_nonneg (show 0 <= z + s by omega) (show 0 <= b0 - z by omega)
  have extra := Int.add_nonneg h1 h2
  rw [show (a0 - z) * (b0 - s) + (z + s) * (b0 - z) =
      a0 * b0 - s * (a0 - b0) - z ^ 2 by ring1] at extra
  omega

end PencilBounds
