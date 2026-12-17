/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Order.Zorn

/-!
# Total comparison on a commutative semiring

An additive cancellative preorder in which every element is nonnegative
and multiplication is monotone extends to a total such preorder without
collapsing the unit. This applies to auxiliary price comparisons. It does
not require cancellation or totality of the original restriction relation.
-/

set_option autoImplicit false

namespace SemiringComparison

variable {A : Type*} [CommSemiring A]

/-- A comparison on all elements, with cancellation only for addition. -/
structure IsProper (r : Set (Prod A A)) : Prop where
  refl : forall a, r (a, a)
  trans : forall {a b c}, r (a, b) -> r (b, c) -> r (a, c)
  nonneg : forall a, r (0, a)
  add : forall {a b}, r (a, b) -> forall c, r (a + c, b + c)
  mul : forall {a b}, r (a, b) -> forall c, r (a * c, b * c)
  cancel : forall {a b c}, r (a + c, b + c) -> r (a, b)
  proper : Not (r (1, 0))

variable {r : Set (Prod A A)}

/-- Add two comparisons with independent left and right sides. -/
theorem IsProper.sum (h : IsProper r) {a b c d : A} (x : r (a, b)) (y : r (c, d)) :
    r (a + c, b + d) := by
  apply h.trans (h.add x c)
  rw [add_comm b c, add_comm b d]
  exact h.add y b

/-- Adjoin one comparison with a multiplier for its use in any context. -/
def adjoin (r : Set (Prod A A)) (u v : A) : Set (Prod A A) :=
  fun p => Exists fun y => r (p.1 + v * y, p.2 + u * y)

/-- The multiplier zero keeps all previous comparisons. -/
theorem subset_adjoin (r : Set (Prod A A)) (u v : A) : r <= adjoin r u v := by
  intro p hp
  refine Exists.intro 0 ?_
  rw [mul_zero, mul_zero, add_zero, add_zero]
  exact hp

/-- The multiplier one witnesses the requested order. -/
theorem IsProper.adjoined (h : IsProper r) (u v : A) : adjoin r u v (u, v) := by
  refine Exists.intro 1 ?_
  simpa only [mul_one, add_comm v u] using h.refl (u + v)

/-- No other obstruction is needed after checking that the unit survives. -/
theorem IsProper.extend (h : IsProper r) (u v : A) (ok : Not (adjoin r u v (1, 0))) :
    IsProper (adjoin r u v) := by
  constructor
  case refl => exact fun a => subset_adjoin r u v (h.refl a)
  case trans =>
    intro a b c l m
    let y := Exists.choose l
    have hy := Exists.choose_spec l
    let z := Exists.choose m
    have hz := Exists.choose_spec m
    change r (a + v * y, b + u * y) at hy
    change r (b + v * z, c + u * z) at hz
    refine Exists.intro (y + z) ?_
    change r (a + v * (y + z), c + u * (y + z))
    apply h.cancel (c := b)
    rw [mul_add, mul_add]
    rw [show a + (v * y + v * z) + b = a + v * y + (b + v * z) by ac_rfl,
      show c + (u * y + u * z) + b = b + u * y + (c + u * z) by ac_rfl]
    exact h.sum hy hz
  case nonneg => exact fun a => subset_adjoin r u v (h.nonneg a)
  case add =>
    intro a b e c
    let y := Exists.choose e
    have hy := Exists.choose_spec e
    refine Exists.intro y ?_
    change r (a + c + v * y, b + c + u * y)
    rw [add_right_comm a, add_right_comm b]
    exact h.add hy c
  case mul =>
    intro a b e c
    let y := Exists.choose e
    have hy := Exists.choose_spec e
    refine Exists.intro (y * c) ?_
    change r (a * c + v * (y * c), b * c + u * (y * c))
    rw [<- mul_assoc, <- mul_assoc, <- add_mul, <- add_mul]
    exact h.mul hy c
  case cancel =>
    intro a b c e
    let y := Exists.choose e
    have hy := Exists.choose_spec e
    change r (a + c + v * y, b + c + u * y) at hy
    rw [add_right_comm a, add_right_comm b] at hy
    exact Exists.intro y (h.cancel hy)
  case proper => exact ok

/-- Contradictions in both directions would already collapse the original unit. -/
theorem IsProper.alternative (h : IsProper r) (u v : A) :
    Or (IsProper (adjoin r u v)) (IsProper (adjoin r v u)) := by
  by_cases bad : adjoin r u v (1, 0)
  case neg => exact Or.inl (h.extend u v bad)
  case pos =>
    refine Or.inr (h.extend v u ?_)
    intro bad'
    let y := Exists.choose bad
    have hy := Exists.choose_spec bad
    let z := Exists.choose bad'
    have hz := Exists.choose_spec bad'
    change r (1 + v * y, 0 + u * y) at hy
    change r (1 + u * z, 0 + v * z) at hz
    rw [zero_add] at hy hz
    have t := h.sum (h.mul hy z) (h.mul hz y)
    rw [add_mul, add_mul, one_mul, one_mul, mul_right_comm v, mul_right_comm u z] at t
    have k : r (z + y, 0) := by
      apply h.cancel (c := u * y * z + v * z * y)
      rw [zero_add]
      rw [show z + y + (u * y * z + v * z * y) =
        z + v * z * y + (y + u * y * z) by ac_rfl]
      exact t
    have l := h.trans (h.add (h.nonneg z) y) k
    rw [zero_add] at l
    have n := h.mul l u
    rw [zero_mul, mul_comm] at n
    have m := h.add (h.nonneg (v * y)) 1
    rw [zero_add, add_comm] at m
    exact h.proper (h.trans (h.trans m hy) n)

/-- Every proper comparison extends to a total one with the same laws. -/
theorem IsProper.exists_total (hr : IsProper r) :
    Exists fun s : Set (Prod A A) =>
      And (r <= s) (And (IsProper s) (forall a b, Or (s (a, b)) (s (b, a)))) := by
  have e := zorn_subset_nonempty (fun s : Set (Prod A A) => IsProper s) (by
    intro c sub chain ne
    let top : Set (Prod A A) := fun p => Exists fun s => And (c s) (s p)
    have h (s : Set (Prod A A)) (hs : c s) : IsProper s := sub hs
    have lift (s : Set (Prod A A)) (hs : c s) : s <= top :=
      fun _ hp => Exists.intro s (And.intro hs hp)
    let t := ne.some
    have ht : c t := ne.some_mem
    refine Exists.intro top (And.intro ?_ fun s hs => lift s hs)
    change IsProper top
    constructor
    case refl => exact fun a => lift t ht ((h t ht).refl a)
    case trans =>
      intro a b d l m
      let u := Exists.choose l
      let v := Exists.choose m
      have x := Exists.choose_spec l
      have y := Exists.choose_spec m
      rcases chain.total x.1 y.1 with uv | vu
      case inl => exact lift v y.1 ((h v y.1).trans (uv x.2) y.2)
      case inr => exact lift u x.1 ((h u x.1).trans x.2 (vu y.2))
    case nonneg => exact fun a => lift t ht ((h t ht).nonneg a)
    case add =>
      intro a b l d
      have x := Exists.choose_spec l
      exact lift _ x.1 ((h _ x.1).add x.2 d)
    case mul =>
      intro a b l d
      have x := Exists.choose_spec l
      exact lift _ x.1 ((h _ x.1).mul x.2 d)
    case cancel =>
      intro a b d l
      have x := Exists.choose_spec l
      exact lift _ x.1 ((h _ x.1).cancel x.2)
    case proper =>
      intro l
      have x := Exists.choose_spec l
      exact (h _ x.1).proper x.2) r hr
  let s := e.choose
  have m := e.choose_spec.2
  have h : IsProper s := m.1
  refine Exists.intro s (And.intro e.choose_spec.1 (And.intro h ?_))
  intro u v
  rcases h.alternative u v with l | l
  case inl => exact Or.inl (m.2 l (subset_adjoin s u v) (h.adjoined u v))
  case inr => exact Or.inr (m.2 l (subset_adjoin s v u) (h.adjoined v u))

/-- A proper comparison reflects the usual order on the natural scalars. -/
theorem IsProper.nat_iff (h : IsProper r) (m n : Nat) :
    r ((m : A), (n : A)) <-> m <= n := by
  have mono {i j : Nat} (l : i <= j) : r ((i : A), (j : A)) := by
    have k := Nat.exists_eq_add_of_le l
    rw [k.choose_spec, Nat.cast_add, add_comm]
    simpa only [zero_add] using h.add (h.nonneg (k.choose : A)) (i : A)
  refine Iff.intro (fun e => ?_) (fun l => mono l)
  apply le_of_not_gt
  intro gt
  have b := h.trans (mono (Nat.succ_le_of_lt gt)) e
  rw [Nat.cast_succ, add_comm] at b
  apply h.proper
  apply h.cancel (c := (n : A))
  rwa [zero_add]

/-- Freely allow a common additive summand on both sides of a comparison. -/
def stabilize (r : Set (Prod A A)) : Set (Prod A A) :=
  fun p => Exists fun c => r (p.1 + c, p.2 + c)

/-- The only obstruction to stabilizing a compatible preorder is that some
    element can already absorb an extra copy of the unit. -/
theorem stabilize_iff (refl : forall a, r (a, a))
    (trans : forall {a b c}, r (a, b) -> r (b, c) -> r (a, c))
    (nonneg : forall a, r (0, a))
    (add : forall {a b}, r (a, b) -> forall c, r (a + c, b + c))
    (mul : forall {a b}, r (a, b) -> forall c, r (a * c, b * c)) :
    IsProper (stabilize r) <-> forall z, Not (r (1 + z, z)) := by
  constructor
  case mp =>
    intro h z e
    apply h.proper
    refine Exists.intro z ?_
    rwa [zero_add]
  case mpr =>
    intro ok
    have lift {a b : A} (e : r (a, b)) : stabilize r (a, b) := by
      refine Exists.intro 0 ?_
      rwa [add_zero, add_zero]
    constructor
    case refl => exact fun a => lift (refl a)
    case trans =>
      intro a b c l m
      let x := Exists.choose l
      let y := Exists.choose m
      refine Exists.intro (x + y) ?_
      change r (a + (x + y), c + (x + y))
      have s : r (a + x + y, b + x + y) := add (Exists.choose_spec l) y
      have t : r (b + y + x, c + y + x) := add (Exists.choose_spec m) x
      rw [add_right_comm b, add_right_comm c] at t
      rw [<- add_assoc, <- add_assoc]
      exact trans s t
    case nonneg => exact fun a => lift (nonneg a)
    case add =>
      intro a b e c
      let z := Exists.choose e
      refine Exists.intro z ?_
      change r (a + c + z, b + c + z)
      rw [add_right_comm a, add_right_comm b]
      exact add (Exists.choose_spec e) c
    case mul =>
      intro a b e c
      let z := Exists.choose e
      refine Exists.intro (z * c) ?_
      change r (a * c + z * c, b * c + z * c)
      rw [<- add_mul, <- add_mul]
      exact mul (Exists.choose_spec e) c
    case cancel =>
      intro a b c e
      let z := Exists.choose e
      refine Exists.intro (c + z) ?_
      change r (a + (c + z), b + (c + z))
      rw [<- add_assoc, <- add_assoc]
      exact Exists.choose_spec e
    case proper =>
      intro e
      have h : r (1 + Exists.choose e, 0 + Exists.choose e) := Exists.choose_spec e
      rw [zero_add] at h
      exact ok _ h

end SemiringComparison
