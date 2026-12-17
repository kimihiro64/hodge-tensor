/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

/-!
# Two simultaneous lookup tables

A finite averaging argument chooses a single code for both directions.
A separate arithmetic comparison bounds the cheapest of three constructions.
-/

set_option autoImplicit false

namespace InformationTheory.TwoReaders

/-- The two observations of one label. -/
abbrev Cell := Prod Nat Nat

/-- Separate colourings of the two alphabets. -/
structure Code where
  /-- The colour sent by the first reader. -/
  x : Nat -> Nat
  /-- The colour sent by the second reader. -/
  y : Nat -> Nat

/-- Two different cells are indistinguishable by at least one lookup. -/
def conflict (s : Code) (e f : Cell) : Prop :=
  Not (e = f) /\
    ((e.1 = f.1 /\ s.y e.2 = s.y f.2) \/
     (e.2 = f.2 /\ s.x e.1 = s.x f.1))

/-- The cell can be recovered by either lookup. -/
def safe (es : List Cell) (s : Code) (e : Cell) : Prop :=
  forall f, List.Mem f es -> Not (conflict s e f)

open Classical in
/-- The indicator that one of the two lookups can fail. -/
noncomputable def loss (es : List Cell) (e : Cell) (s : Code) : Nat :=
  if safe es s e then 0 else 1

/-- Sum a natural-valued function on a list with its multiplicities. -/
def countOn {A : Type} : List A -> (A -> Nat) -> Nat
  | [], _ => 0
  | a::as, f => f a + countOn as f

/-- Summation distributes over addition. -/
theorem countAdd {A : Type} (xs : List A) (f g : A -> Nat) :
    countOn xs (fun x => f x + g x) = countOn xs f + countOn xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [countOn, ih]
    omega

/-- Finite double counting permits either order of summation. -/
theorem commute {A B : Type} (xs : List A) (ys : List B) (f : A -> B -> Nat) :
    countOn xs (fun x => countOn ys (f x)) =
      countOn ys (fun y => countOn xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = countOn ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [countOn, Nat.zero_add]; exact ih
  | cons x xs ih =>
    simp only [countOn, ih]
    exact (countAdd ys (f x) (fun y => countOn xs (fun x => f x y))).symm

/-- Sum the pointwise upper bounds over a list. -/
theorem countBound {A : Type} (xs : List A) (f : A -> Nat) (n : Nat)
    (h : forall x, List.Mem x xs -> 2*f x <= n) :
    2*countOn xs f <= xs.length*n := by
  induction xs with
  | nil => simp [countOn]
  | cons x xs ih =>
    have ha := h x (List.Mem.head _)
    have hb := ih (fun y hy => h y (List.Mem.tail _ hy))
    rw [countOn, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A strict integer lower bound gives a full unit of slack per entry. -/
theorem countAbove {A : Type} (xs : List A) (f : A -> Nat) (n : Nat)
    (h : forall x, List.Mem x xs -> n < 2*f x) :
    xs.length*(n+1) <= 2*countOn xs f := by
  induction xs with
  | nil => simp [countOn]
  | cons x xs ih =>
    have ha := h x (List.Mem.head _)
    have hb := ih (fun y hy => h y (List.Mem.tail _ hy))
    rw [countOn, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A per-cell failure rate at most one half gives a common code with that rate. -/
theorem commonCode (es : List Cell) (ss : List Code) (nonempty : 0 < ss.length)
    (h : forall e, List.Mem e es -> 2*countOn ss (loss es e) <= ss.length) :
    Exists fun s => List.Mem s ss /\ 2*countOn es (fun e => loss es e s) <= es.length := by
  apply Classical.byContradiction
  intro hn
  have a := countBound es (fun e => countOn ss (loss es e)) ss.length h
  rw [commute es ss (loss es)] at a
  have b := countAbove ss (fun s => countOn es (fun e => loss es e s)) es.length
    (by
      intro s hs
      apply Classical.byContradiction
      intro he
      exact hn (Exists.intro s (And.intro hs (by omega))))
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ss.length es.length] at b
  omega

/-- Either received colour and the other full observation identify a safe cell. -/
theorem bothLookups {es : List Cell} {s : Code} {e f : Cell}
    (he : safe es s e) (hf : List.Mem f es) :
    ((e.1, s.y e.2) = (f.1, s.y f.2) -> e = f) /\
    ((s.x e.1, e.2) = (s.x f.1, f.2) -> e = f) := by
  constructor
  . intro h
    rw [Prod.mk.injEq] at h
    exact Classical.byContradiction fun ne => he f hf (And.intro ne (Or.inl h))
  . intro h
    rw [Prod.mk.injEq] at h
    exact Classical.byContradiction fun ne => he f hf (And.intro ne (Or.inr (And.intro h.2 h.1)))

/- U, V and I represent H(X|Y), H(Y|X) and mutual information.
   a, b and c are the three nonnegative detour lengths. -/
/-- The three contributions to the entropy lower price. -/
def base (a b c U V I : Int) := a*(U+I)+b*(V+I)+c*(U+V+I)

/-- Two crossed product bounds control the two terms with exchanged weights. -/
theorem exchange {a b u v t : Int} (ha : 0 <= a) (hb : 0 <= b)
    (hu : 0 <= u) (hv : 0 <= v) (h1 : t <= a*v) (h2 : t <= b*u) :
    2*t <= a*u+b*v := by
  by_cases e : a <= b
  . by_cases f : u <= v
    . have q := Int.mul_nonneg (show 0 <= b-a by omega) (show 0 <= v-u by omega)
      grind
    . have q := Int.mul_le_mul_of_nonneg_left (show v <= u by omega) ha
      have r := Int.mul_le_mul_of_nonneg_right e hv
      omega
  . by_cases f : u <= v
    . have q := Int.mul_le_mul_of_nonneg_left f hb
      have r := Int.mul_le_mul_of_nonneg_right (show b <= a by omega) hu
      omega
    . have q := Int.mul_nonneg (show 0 <= a-b by omega) (show 0 <= u-v by omega)
      grind

/-- The smallest of three additional prices is at most one seventh of the base. -/
theorem seventh {a b c U V I t : Int}
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c)
    (hu : 0 <= U) (hv : 0 <= V) (hi : 0 <= I)
    (na : t <= a*V) (nb : t <= b*U) (nc : t <= c*I) :
    7*t <= base a b c U V I := by
  have ab := exchange ha hb hu hv na nb
  have ac := exchange ha hc hi hv na nc
  have bc := exchange hb hc hi hu nb nc
  unfold base
  simp only [Int.mul_add]
  omega

/-- Combining the three upper representations bounds the relative price. -/
theorem priceRange {a b c U V I low high : Int}
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c)
    (hu : 0 <= U) (hv : 0 <= V) (hi : 0 <= I)
    (l : base a b c U V I <= low)
    (x : high <= base a b c U V I + a*V)
    (y : high <= base a b c U V I + b*U)
    (z : high <= base a b c U V I + c*I) :
    7*high <= 8*low := by
  have h := seventh (t := high-base a b c U V I) ha hb hc hu hv hi
    (by omega) (by omega) (by omega)
  omega

end InformationTheory.TwoReaders
