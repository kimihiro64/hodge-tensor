/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Order.PriceComparison
import Mathlib.Tactic.Ring.Basic

/-!
# A diagonal test for simultaneous upper prices

Evaluate polynomials with natural coefficients at the proposed objects
and at their prices. A common point exists precisely when every natural
scalar below such a polynomial is at most its price. Only the specified
objects are tested. We remove arbitrary multiplicative contexts using
finite geometric sums, and remove an additive term by repetition.
-/

set_option autoImplicit false

namespace SemiringComparison

variable {A I : Type*} [CommSemiring A] {r : Set (Prod A A)}
    {X : I -> A} {p : I -> Real}

/-- Evaluate the same expression on the objects and on their prices. -/
inductive Priced (X : I -> A) (p : I -> Real) : A -> Real -> Prop
  | nat (n : Nat) : Priced X p (n : A) (n : Real)
  | input (i : I) : Priced X p (X i) (p i)
  | add {a b x y} : Priced X p a x -> Priced X p b y -> Priced X p (a+b) (x+y)
  | mul {a b x y} : Priced X p a x -> Priced X p b y -> Priced X p (a*b) (x*y)

/-- Nonnegative prices propagate to all natural polynomials. -/
theorem Priced.nonneg (hp : forall i, 0 <= p i) {a : A} {x : Real}
    (h : Priced X p a x) : 0 <= x := by
  induction h with
  | nat n => exact Nat.cast_nonneg _
  | input i => exact hp i
  | add _ _ u v => exact add_nonneg u v
  | mul _ _ u v => exact mul_nonneg u v

/-- An expression can be replicated independently. -/
theorem Priced.pow {a : A} {x : Real} (h : Priced X p a x) (n : Nat) :
    Priced X p (a^n) (x^n) := by
  induction n with
  | zero => simpa using (Priced.nat (X := X) (p := p) 1)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

/-- The same point is used for both factors of every product. -/
theorem Priced.sound {a : A} {x : Real} (h : Priced X p a x)
    (f : RingHom A Real) (pos : forall b, 0 <= f b) (fits : forall i, f (X i) <= p i) :
    f a <= x := by
  induction h with
  | nat n => exact (map_natCast f _).le
  | input i => exact fits i
  | add _ _ u v =>
    rw [map_add]
    exact add_le_add u v
  | mul _ _ u v =>
    rw [map_mul]
    exact mul_le_mul u v (pos _) ((pos _).trans u)

private def block {B : Type*} [CommSemiring B] (u m : B) : Nat -> B
  | 0 => 1
  | n+1 => m * block u m n + u^(n+1)

private theorem block_eq {B : Type*} [CommSemiring B] (u m : B) (n : Nat) :
    u * block u m n + m^(n+1) = m * block u m n + u^(n+1) := by
  induction n with
  | zero => simp [block, add_comm]
  | succ n ih =>
    rw [block, pow_succ m (n+1), pow_succ u (n+1), mul_add, mul_add]
    calc
      _ = m * (u * block u m n + m^(n+1)) + u^(n+1) * u := by ring
      _ = _ := by
        rw [ih]
        ring

private theorem block_price {u : A} {a : Real} (e : Priced X p u a) (m k : Nat) :
    Priced X p (block u m k) (block a m k) := by
  induction k with
  | zero => simpa [block] using (Priced.nat (X := X) (p := p) 1)
  | succ n ih => exact ((Priced.nat m).mul ih).add (e.pow (n+1))

private def controlled (r : Set (Prod A A)) (X : I -> A) (p : I -> Real) (x y : A) : Prop :=
  Exists fun C : Real => And (0 < C) (forall eps : Real, 0 < eps ->
    Exists fun d : Nat => Exists fun b : A => Exists fun w : Real =>
    Exists fun e : A => Exists fun v : Real =>
      And (0 < d) (And (r ((d : A), b)) (And (Priced X p b w)
        (And (w <= C * d) (And (Priced X p e v)
          (And (v <= eps * d) (r (x*b, y*b + e))))))))

private theorem block_lower (h : IsProper r) (u : A) (m k : Nat) :
    r (((m^k : Nat) : A), block u m k) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_one, block]
    exact h.refl _
  | succ n ih =>
    rw [pow_succ, Nat.cast_mul, block]
    have l := h.mul ih (m : A)
    rw [mul_comm (block _ _ _)] at l
    have t := h.sum l (h.nonneg (u^(n+1)))
    rwa [add_zero] at t

private theorem block_upper {a b : Real} (ha : 0 <= a) (lt : a < b) (k : Nat) :
    block a b k <= b / (b-a) * b^k := by
  have pos := sub_pos.mpr lt
  have eq : b = b / (b-a) * (b-a) := (div_eq_iff pos.ne').mp rfl
  apply le_of_mul_le_mul_right _ pos
  rw [mul_right_comm (b / _), <- eq, mul_sub, mul_comm _ b, mul_comm _ a]
  have u := (block_eq a b k).symm
  have l := le_add_of_nonneg_right (a := b * block a b k) (pow_nonneg ha (k+1))
  rw [u, pow_succ' b] at l
  exact sub_le_iff_le_add.mpr (by rwa [add_comm (b * b ^ k)])

private theorem decay {a b N eps : Real} (ha : 0 <= a) (lt : a < b) (hn : 0 <= N)
    (ep : 0 < eps) : Exists fun k : Nat => a^(k+1) * N <= eps * b^k := by
  have hb := ha.trans_lt lt
  have t := add_pos_of_nonneg_of_pos (mul_nonneg ha hn) zero_lt_one
  have ex := exists_pow_lt_of_lt_one (div_pos ep t) ((div_lt_one hb).mpr lt)
  let k := ex.choose
  have h := mul_lt_mul_of_pos_right ex.choose_spec t
  have eq : eps = eps / (a*N+1) * (a*N+1) := (div_eq_iff t.ne').mp rfl
  rw [<- eq] at h
  have u : (a/b)^k * (a*N) <= eps := by
    apply le_trans _ h.le
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg (div_nonneg ha hb.le) k)
  have j := mul_le_mul_of_nonneg_right u (pow_nonneg hb.le k)
  rw [mul_right_comm, <- mul_pow] at j
  have m : a = a/b * b := (div_eq_iff hb.ne').mp rfl
  rw [<- m] at j
  refine Exists.intro k ?_
  rwa [pow_succ, mul_assoc]

private theorem controlled_input (h : IsProper r) (bd : forall c, Exists fun k : Nat =>
    r (c, (k : A))) {u : A} {a : Real} (e : Priced X p u a) (ha : 0 <= a)
    {m : Nat} (lt : a < m) (c : A) : controlled r X p (u*c) ((m : A)*c) := by
  have hm := ha.trans_lt lt
  have cp := div_pos hm (sub_pos.mpr lt)
  refine Exists.intro _ (And.intro cp ?_)
  intro eps hp
  have b := bd c
  let N := b.choose
  have t := decay ha lt (Nat.cast_nonneg N) hp
  let k := t.choose
  refine Exists.intro (m^k) (Exists.intro (block u m k)
    (Exists.intro (block a m k) (Exists.intro (u^(k+1) * N)
    (Exists.intro (a^(k+1) * N) ?_))))
  refine And.intro (Nat.pow_pos (Nat.cast_pos.mp hm)) (And.intro (block_lower h u m k)
    (And.intro (block_price e m k) (And.intro ?_
      (And.intro ((e.pow (k+1)).mul (.nat N)) (And.intro ?_ ?_)))))
  case refine_1 =>
    rw [Nat.cast_pow]
    exact block_upper ha lt k
  case refine_2 =>
    rw [Nat.cast_pow]
    exact t.choose_spec
  case refine_3 =>
    have l := h.sum (h.refl (u * block u (m : A) k)) (h.nonneg ((m : A)^(k+1)))
    rw [add_zero, block_eq] at l
    have j := h.mul l c
    rw [add_mul, mul_right_comm u, mul_right_comm (m : A)] at j
    have b' := h.mul b.choose_spec (u^(k+1))
    rw [mul_comm c, mul_comm (b.choose : A)] at b'
    exact h.trans j (h.sum (h.refl _) b')

private theorem controlled_add (h : IsProper r) (hp : forall i, 0 <= p i)
    {x y u v : A} (l : controlled r X p x y) (t : controlled r X p u v) :
    controlled r X p (x + u) (y + v) := by
  cases l
  rename_i C l
  cases t
  rename_i D t
  refine Exists.intro _ (And.intro (mul_pos l.1 t.1) ?_)
  intro eps ep
  have half := half_pos ep
  have dl := div_pos half t.1
  have dt := div_pos half l.1
  cases l.2 _ dl
  rename_i m L
  cases L
  rename_i a L
  cases L
  rename_i w L
  cases L
  rename_i e L
  cases L
  rename_i q L
  cases t.2 _ dt
  rename_i n T
  cases T
  rename_i b T
  cases T
  rename_i z T
  cases T
  rename_i f T
  cases T
  rename_i s T
  have dim := h.mul L.2.1 (n : A)
  have dim' := h.mul T.2.1 a
  rw [mul_comm (n : A), mul_comm b] at dim'
  have big := h.trans dim dim'
  rw [<- Nat.cast_mul] at big
  have la := L.2.2.1
  have ta := T.2.2.1
  have le := L.2.2.2.2.1
  have te := T.2.2.2.2.1
  refine Exists.intro (m*n) (Exists.intro (a*b) (Exists.intro (w*z)
    (Exists.intro (e*b + f*a) (Exists.intro (q*z + s*w) ?_))))
  refine And.intro (Nat.mul_pos L.1 T.1) (And.intro big (And.intro (la.mul ta)
    (And.intro ?_ (And.intro ((le.mul ta).add (te.mul la)) (And.intro ?_ ?_)))))
  case refine_1 =>
    rw [Nat.cast_mul]
    refine (mul_le_mul L.2.2.2.1 T.2.2.2.1 (ta.nonneg hp)
      (mul_nonneg l.1.le (Nat.cast_nonneg _))).trans_eq ?_
    ac_rfl
  case refine_2 =>
    have ll := mul_le_mul L.2.2.2.2.2.1 T.2.2.2.1 (ta.nonneg hp)
      (mul_nonneg dl.le (Nat.cast_nonneg _))
    have tt := mul_le_mul T.2.2.2.2.2.1 L.2.2.2.1 (la.nonneg hp)
      (mul_nonneg dt.le (Nat.cast_nonneg _))
    rw [Nat.cast_mul]
    refine (add_le_add ll tt).trans_eq ?_
    have hx : eps/2 = eps/2 / D * D := (div_eq_iff t.1.ne').mp rfl
    have hy : eps/2 = eps/2 / C * C := (div_eq_iff l.1.ne').mp rfl
    rw [mul_mul_mul_comm (eps/2 / D), mul_mul_mul_comm (eps/2 / C), <- hx, <- hy,
      mul_comm (n : Real) (m : Real), <- add_mul, add_halves]
  case refine_3 =>
    have k := h.sum (h.mul L.2.2.2.2.2.2 b) (h.mul T.2.2.2.2.2.2 a)
    rw [add_mul, add_mul] at k
    rw [add_mul, add_mul]
    rw [show x * (a*b) + u * (a*b) = x*a*b + u*b*a by ac_rfl,
      show y * (a*b) + v * (a*b) + (e*b + f*a) =
        y*a*b + e*b + (v*b*a + f*a) by ac_rfl]
    exact k


private theorem controlled_all (h : IsProper r) (bd : forall c, Exists fun k : Nat =>
    r (c, (k : A))) (hp : forall i, 0 <= p i) {x y : A}
    (c : Combination (upperTests X p) x y) : controlled r X p x y := by
  induction c with
  | zero =>
    refine Exists.intro 1 (And.intro zero_lt_one ?_)
    intro eps he
    refine Exists.intro 1 (Exists.intro 1 (Exists.intro 1
      (Exists.intro 0 (Exists.intro 0 ?_))))
    have u : Priced X p 1 1 := by simpa using (Priced.nat (X := X) (p := p) 1)
    have z : Priced X p 0 0 := by simpa using (Priced.nat (X := X) (p := p) 0)
    simp only [Nat.cast_one, mul_one, zero_add]
    exact And.intro Nat.zero_lt_one (And.intro (h.refl _) (And.intro u
      (And.intro le_rfl (And.intro z (And.intro he.le (h.refl _))))))
  | @step u v a b k q _ ih =>
    refine controlled_add h hp ?_ ih
    cases q
    rename_i i q
    cases q
    rename_i n q
    cases q
    rename_i m q
    have ca : u = X i * n := congrArg Prod.fst q.2.2
    have cb : v = (m : A) := congrArg Prod.snd q.2.2
    rw [ca, cb]
    exact controlled_input h bd ((Priced.input i).mul (Priced.nat n))
      (mul_nonneg (hp i) (Nat.cast_nonneg _)) q.2.1 k

private theorem exclude (h : IsProper r) (bd : forall c, Exists fun k : Nat =>
    r (c, (k : A))) (hp : forall i, 0 <= p i)
    (test : forall a w, Priced X p a w -> forall d : Nat, r ((d : A), a) -> (d : Real) <= w)
    {x y : A} (c : Combination (upperTests X p) x y) (bad : r (1+y, x)) : False := by
  have cc := controlled_all h bd hp c
  cases cc.choose_spec.2 _ (half_pos (zero_lt_one : (0 : Real) < 1))
  rename_i d g
  cases g
  rename_i b g
  cases g
  rename_i w g
  cases g
  rename_i e g
  cases g
  rename_i v g
  have l := h.trans (h.mul bad b) g.2.2.2.2.2.2
  rw [add_mul, one_mul, add_comm (y*b)] at l
  have t := test e v g.2.2.2.2.1 d (h.trans g.2.1 (h.cancel l))
  have pos : (0 : Real) < d := Nat.cast_pos.mpr g.1
  have lt := mul_lt_mul_of_pos_right (half_lt_self zero_lt_one) pos
  rw [one_mul] at lt
  exact lt.not_ge (t.trans g.2.2.2.2.2.1)

variable (refl : forall a, r (a, a))
    (trans : forall {a b c}, r (a, b) -> r (b, c) -> r (a, c))
    (nonneg : forall a, r (0, a))
    (add : forall {a b}, r (a, b) -> forall c, r (a + c, b + c))
    (mul : forall {a b}, r (a, b) -> forall c, r (a * c, b * c))
    (bound : forall a, Exists fun k : Nat => r (a, (k : A)))
    (hp : forall i, 0 <= p i)
    (test : forall a w, Priced X p a w -> forall d : Nat, r ((d : A), a) -> (d : Real) <= w)

include refl trans nonneg add bound test in
private theorem stable_test (a : A) (w : Real) (e : Priced X p a w) (d : Nat)
    (l : stabilize r ((d : A), a)) : (d : Real) <= w := by
  cases l
  rename_i z l
  change r ((d : A) + z, a + z) at l
  have k := bound z
  have repeat_le (n : Nat) : r ((d : A) * n + z, a * n + z) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, mul_zero, mul_zero, zero_add]
      exact refl _
    | succ n ih =>
      have s := add ih (d : A)
      have t := add l (a * n)
      rw [add_right_comm _ z, add_right_comm (a*n) z] at s
      rw [add_right_comm (d : A) z, add_right_comm a z, add_comm (d : A) (a*n),
        add_comm a (a*n)] at t
      rw [Nat.cast_succ, mul_add, mul_add, mul_one, mul_one]
      exact trans s t
  have price (n : Nat) : (d : Real) * n <= w * n + k.choose := by
    have x := add (nonneg z) ((d : A)*n)
    rw [zero_add, add_comm z] at x
    have y := add k.choose_spec (a*n)
    rw [add_comm z, add_comm (k.choose : A)] at y
    have co := trans (trans x (repeat_le n)) y
    rw [<- Nat.cast_mul] at co
    have g := test _ _ ((e.mul (.nat n)).add (.nat k.choose)) _ co
    rwa [Nat.cast_mul] at g
  apply le_of_not_gt
  intro gt
  have pos := sub_pos.mpr gt
  have u := exists_nat_gt ((k.choose : Real) / (d - w))
  have lt := mul_lt_mul_of_pos_right u.choose_spec pos
  have eq : (k.choose : Real) = k.choose / ((d : Real) - w) * (d - w) :=
    (div_eq_iff pos.ne').mp rfl
  rw [<- eq, mul_comm, sub_mul] at lt
  exact (price u.choose).not_gt (by rw [add_comm]; exact lt_sub_iff_add_lt.mp lt)

include refl trans nonneg add mul bound hp in
/-- A common point obeying all weak upper caps exists exactly when every
    natural scalar below a natural polynomial in the objects is at most
    the price of the same polynomial. No other objects need to be tested. -/
theorem exists_prices_iff_polynomials :
    (Exists fun f : RingHom A Real =>
      And (forall a, 0 <= f a) (And (forall a b, r (a, b) -> f a <= f b)
        (forall i, f (X i) <= p i))) <->
      forall a w, Priced X p a w -> forall d : Nat, r ((d : A), a) -> (d : Real) <= w := by
  constructor
  case mp =>
    intro e a w f d l
    have t := e.choose_spec.2.1 _ _ l
    rw [map_natCast] at t
    exact t.trans (f.sound e.choose e.choose_spec.1 e.choose_spec.2.2)
  case mpr =>
    intro checks
    have s := stable_test refl trans nonneg add bound checks
    have h := (stabilize_iff refl trans nonneg add mul).mpr (by
      intro z l
      have t : stabilize r (((1 : Nat) : A), ((0 : Nat) : A)) := by
        refine Exists.intro z ?_
        rwa [Nat.cast_one, Nat.cast_zero, zero_add]
      have g := s _ _ (.nat 0) 1 t
      rw [Nat.cast_one, Nat.cast_zero] at g
      exact zero_lt_one.not_ge g)
    have b (a : A) : Exists fun k : Nat => stabilize r (a, (k : A)) := by
      refine Exists.intro (bound a).choose (Exists.intro 0 ?_)
      rw [add_zero, add_zero]
      exact (bound a).choose_spec
    apply (exists_prices_iff refl trans nonneg add mul bound X p hp).mpr
    intro x y z c bad
    exact exclude h b hp s c (Exists.intro z bad)

end SemiringComparison
