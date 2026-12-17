/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Order.RealComparison
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Finite obstructions to simultaneous upper prices

For a bounded comparison on a commutative semiring, prescribing weak
upper bounds at one real point is equivalent to excluding an explicit
finite comparison. The certificate combines the proposed inequalities
in arbitrary multiplicative contexts, with one common additive summand.
-/

set_option autoImplicit false

namespace SemiringComparison

variable {A : Type*} [CommSemiring A] {r G : Set (Prod A A)}

/-- A finite sum of required comparisons with arbitrary multipliers. -/
inductive Combination (G : Set (Prod A A)) : A -> A -> Prop
  | zero : Combination G 0 0
  | step {u v a b : A} (c : A) (p : G (u, v)) (t : Combination G a b) :
      Combination G (u * c + a) (v * c + b)

variable {x y : A}

/-- Combining two finite certificates concatenates their terms. -/
theorem Combination.add (e : Combination G x y) {a b : A} (l : Combination G a b) :
    Combination G (x + a) (y + b) := by
  induction e with
  | zero => simpa only [zero_add] using l
  | step c p _ ih =>
    rw [add_assoc, add_assoc]
    exact .step c p ih

/-- The same factor can multiply every term on both sides. -/
theorem Combination.mul (e : Combination G x y) (d : A) :
    Combination G (x*d) (y*d) := by
  induction e with
  | zero =>
    rw [zero_mul]
    exact .zero
  | step c p _ ih =>
    rw [add_mul, add_mul, mul_assoc, mul_assoc]
    exact .step (c*d) p ih

/-- A real point satisfying all required comparisons respects every combination. -/
theorem Combination.sound (e : Combination G x y) (f : RingHom A Real)
    (pos : forall a, 0 <= f a) (sat : forall a b, G (a, b) -> f a <= f b) :
    f x <= f y := by
  induction e with
  | zero => exact le_rfl
  | step c p _ ih =>
    rw [map_add, map_add, map_mul, map_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (sat _ _ p) (pos c)) ih

private def augment (r G : Set (Prod A A)) : Set (Prod A A) :=
  fun p => Exists fun x => Exists fun y => And (Combination G x y) (r (p.1 + y, p.2 + x))

private theorem original {a b : A} (p : r (a, b)) : augment r G (a, b) := by
  refine Exists.intro 0 (Exists.intro 0 (And.intro .zero ?_))
  rwa [add_zero, add_zero]

private theorem required (h : IsProper r) {a b : A} (p : G (a, b)) :
    augment r G (a, b) := by
  have z : Combination G a b := by simpa using Combination.step 1 p .zero
  refine Exists.intro a (Exists.intro b (And.intro z ?_))
  rw [add_comm a b]
  exact h.refl _

private theorem proper_augment (h : IsProper r)
    (ok : forall x y, Combination G x y -> Not (r (1 + y, x))) :
    IsProper (augment r G) := by
  constructor
  case refl => exact fun a => original (h.refl a)
  case trans =>
    intro a b c e f
    cases e
    rename_i x e
    cases e
    rename_i y e
    cases f
    rename_i u f
    cases f
    rename_i v f
    refine Exists.intro _ (Exists.intro _ (And.intro (e.1.add f.1) ?_))
    change r (a + (y + v), c + (x + u))
    apply h.cancel (c := b)
    rw [show a + (y + v) + b = a + y + (b + v) by ac_rfl,
      show c + (x + u) + b = b + x + (c + u) by ac_rfl]
    exact h.sum e.2 f.2
  case nonneg => exact fun a => original (h.nonneg a)
  case add =>
    intro a b e c
    cases e
    rename_i x e
    cases e
    rename_i y e
    refine Exists.intro _ (Exists.intro _ (And.intro e.1 ?_))
    change r (a + c + y, b + c + x)
    rw [add_right_comm a, add_right_comm b]
    exact h.add e.2 c
  case mul =>
    intro a b e c
    cases e
    rename_i x e
    cases e
    rename_i y e
    refine Exists.intro _ (Exists.intro _ (And.intro (e.1.mul c) ?_))
    change r (a * c + y * c, b * c + x * c)
    rw [<- add_mul, <- add_mul]
    exact h.mul e.2 c
  case cancel =>
    intro a b c e
    cases e
    rename_i x e
    cases e
    rename_i y e
    refine Exists.intro _ (Exists.intro _ (And.intro e.1 ?_))
    have p : r (a + c + y, b + c + x) := e.2
    rw [add_right_comm a, add_right_comm b] at p
    exact h.cancel p
  case proper =>
    intro e
    cases e
    rename_i x e
    cases e
    rename_i y e
    have p : r (1 + y, 0 + x) := e.2
    rw [zero_add] at p
    exact ok x y e.1 p

variable (refl : forall a, r (a, a))
    (trans : forall {a b c}, r (a, b) -> r (b, c) -> r (a, c))
    (nonneg : forall a, r (0, a))
    (add : forall {a b}, r (a, b) -> forall c, r (a + c, b + c))
    (mul : forall {a b}, r (a, b) -> forall c, r (a * c, b * c))
    (bound : forall a, Exists fun k : Nat => r (a, (k : A)))

include refl trans nonneg add mul bound in
/-- An exact simultaneous comparison criterion. Infeasibility has a finite
    witness even if the required family is infinite. -/
theorem exists_comparison_iff (G : Set (Prod A A)) :
    (Exists fun f : RingHom A Real =>
      And (forall a, 0 <= f a) (And (forall a b, r (a, b) -> f a <= f b)
        (forall a b, G (a, b) -> f a <= f b))) <->
      forall x y z, Combination G x y -> Not (r (1 + y + z, x + z)) := by
  constructor
  case mp =>
    intro e x y z c bad
    have l := e.choose_spec.2.1 _ _ bad
    rw [map_add, map_add, map_add, map_one] at l
    have u := c.sound e.choose e.choose_spec.1 e.choose_spec.2.2
    exact (lt_add_of_pos_left _ zero_lt_one).not_ge ((le_of_add_le_add_right l).trans u)
  case mpr =>
    intro ok
    have h := (stabilize_iff refl trans nonneg add mul).mpr (by
      intro z
      simpa only [add_zero, zero_add] using ok 0 0 z .zero)
    have lift {a b : A} (p : r (a, b)) : stabilize r (a, b) := by
      refine Exists.intro 0 ?_
      rwa [add_zero, add_zero]
    have h' := proper_augment (G := G) h (by
      intro x y c bad
      exact ok x y (Exists.choose bad) c (Exists.choose_spec bad))
    have e := h'.exists_real fun a =>
      Exists.intro (bound a).choose (original (lift (bound a).choose_spec))
    refine Exists.intro e.choose (And.intro e.choose_spec.1 (And.intro ?_ ?_))
    case refine_1 => exact fun a b p => e.choose_spec.2 a b (original (lift p))
    case refine_2 => exact fun a b p => e.choose_spec.2 a b (required h p)

variable {I : Type*}

/-- All strictly larger rational budgets for every tensor. -/
def upperTests (X : I -> A) (p : I -> Real) : Set (Prod A A) :=
  fun t => Exists fun i => Exists fun n : Nat => Exists fun m : Nat =>
    And (0 < n) (And (p i * n < m) (t = (X i * n, (m : A))))

private theorem rational_upper {x y : Real} (hx : 0 <= x)
    (test : forall n m : Nat, 0 < n -> x * n < m -> y * n <= m) : y <= x := by
  apply le_of_not_gt
  intro gt
  have pos := sub_pos.mpr gt
  have e := exists_nat_gt (1 / (y - x))
  let n := e.choose
  have hn : 0 < n := Nat.cast_pos.mp ((div_pos zero_lt_one pos).trans e.choose_spec)
  have eq : (1 : Real) = 1 / (y - x) * (y - x) := (div_eq_iff pos.ne').mp rfl
  have lt := mul_lt_mul_of_pos_right e.choose_spec pos
  rw [<- eq, mul_comm, sub_mul] at lt
  have h := test n (Nat.floor (x * n) + 1) hn (by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _)
  rw [Nat.cast_add, Nat.cast_one, add_comm] at h
  have le := Nat.floor_le (mul_nonneg hx (Nat.cast_nonneg n))
  exact (lt_sub_iff_add_lt.mp lt).not_ge (h.trans (add_le_add le_rfl le))

include refl trans nonneg add mul bound in
/-- Nonnegative real upper prices are jointly feasible exactly when no
    finite combination of strict rational relaxations absorbs a unit. -/
theorem exists_prices_iff (X : I -> A) (p : I -> Real) (hp : forall i, 0 <= p i) :
    (Exists fun f : RingHom A Real =>
      And (forall a, 0 <= f a) (And (forall a b, r (a, b) -> f a <= f b)
        (forall i, f (X i) <= p i))) <->
      forall x y z, Combination (upperTests X p) x y -> Not (r (1 + y + z, x + z)) := by
  rw [<- exists_comparison_iff refl trans nonneg add mul bound]
  constructor
  case mp =>
    intro e
    refine Exists.intro e.choose (And.intro e.choose_spec.1 (And.intro e.choose_spec.2.1 ?_))
    intro a b q
    cases q
    rename_i i q
    cases q
    rename_i n q
    cases q
    rename_i m q
    have ca := congrArg Prod.fst q.2.2
    have cb := congrArg Prod.snd q.2.2
    change a = X i * n at ca
    change b = (m : A) at cb
    rw [ca, cb, map_mul, map_natCast, map_natCast]
    exact (mul_le_mul_of_nonneg_right (e.choose_spec.2.2 i) (Nat.cast_nonneg n)).trans
      q.2.1.le
  case mpr =>
    intro e
    refine Exists.intro e.choose (And.intro e.choose_spec.1 (And.intro e.choose_spec.2.1 ?_))
    intro i
    apply rational_upper (hp i)
    intro n m hn lt
    have q : upperTests X p (X i * n, (m : A)) :=
      Exists.intro i (Exists.intro n (Exists.intro m (And.intro hn (And.intro lt rfl))))
    have h := e.choose_spec.2.2 _ _ q
    rwa [map_mul, map_natCast, map_natCast] at h

end SemiringComparison
