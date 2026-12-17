/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

/-!
# Coding a chain of finite maps

Number each symbol inside its fiber. The last image and the list of numbers
recover the original symbol. Two chains can use the same initial alphabet.
-/

set_option autoImplicit false

namespace InformationTheory.FiberCode

/-- An alphabet and the map that forgets some of its information. -/
structure Stage where
  /-- The ordered list of symbols available at this step. -/
  symbols : List Nat
  /-- The image passed to the next step. -/
  forget : Nat -> Nat

/-- Number of entries above one image. -/
def size (f : Nat -> Nat) (y : Nat) : List Nat -> Nat
  | [] => 0
  | a::xs => (if f a = y then 1 else 0) + size f y xs

/-- Zero-based position of a symbol inside its fiber. -/
def index (f : Nat -> Nat) (x : Nat) : List Nat -> Nat
  | [] => 0
  | a::xs =>
    if a = x then 0 else
      (if f a = f x then 1 else 0) + index f x xs

/-- The code of a listed symbol lies inside its fiber. -/
theorem inRange (f : Nat -> Nat) (x : Nat) (xs : List Nat)
    (h : List.Mem x xs) : index f x xs < size f (f x) xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    by_cases ha : a = x
    . subst a
      simp [index, size]
      omega
    . have hm : x = a \/ List.Mem x xs := List.mem_cons.mp h
      have h' := ih (hm.resolve_left (Ne.symm ha))
      simp only [index, ha, ite_false, size]
      omega

/-- An image and a fiber index determine the symbol. -/
theorem unique (f : Nat -> Nat) (x y : Nat) (xs : List Nat)
    (hx : List.Mem x xs) (hy : List.Mem y xs)
    (hf : f x = f y) (hi : index f x xs = index f y xs) : x = y := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    have mx : x = a \/ List.Mem x xs := List.mem_cons.mp hx
    have my : y = a \/ List.Mem y xs := List.mem_cons.mp hy
    by_cases ax : a = x
    . by_cases ay : a = y
      . exact ax.symm.trans ay
      . have g : f a = f y := by rw [ax, hf]
        rw [index, index, ite_eq_left ax, ite_eq_right ay, ite_eq_left g] at hi
        omega
    . by_cases ay : a = y
      . have g : f a = f x := by rw [ay, hf]
        rw [index, index, ite_eq_right ax, ite_eq_left ay, ite_eq_left g] at hi
        omega
      . rw [index, index, ite_eq_right ax, ite_eq_right ay, hf] at hi
        exact ih (mx.resolve_left (Ne.symm ax)) (my.resolve_left (Ne.symm ay))
          (by omega)

/-- The symbol and each successive image belong to their stage alphabets. -/
def good : List Stage -> Nat -> Prop
  | [], _ => True
  | s::ss, x => List.Mem x s.symbols /\ good ss (s.forget x)

/-- The last image in a chain of stages. -/
def endpoint : List Stage -> Nat -> Nat
  | [], x => x
  | s::ss, x => endpoint ss (s.forget x)

/-- The successive fiber indices sent to an endpoint. -/
def messages : List Stage -> Nat -> List Nat
  | [], _ => []
  | s::ss, x => index s.forget x s.symbols :: messages ss (s.forget x)

/-- Sizes of the corresponding fibers. -/
def capacities : List Stage -> Nat -> List Nat
  | [], _ => []
  | s::ss, x =>
    size s.forget (s.forget x) s.symbols :: capacities ss (s.forget x)

/-- Each transmitted symbol lies below its capacity, with matching list lengths. -/
def within : List Nat -> List Nat -> Prop
  | [], [] => True
  | i::xs, n::ys => i < n /\ within xs ys
  | _, _ => False

/-- Every admissible chain sends valid symbols. -/
theorem boundedMessages (ss : List Stage) (x : Nat) (h : good ss x) :
    within (messages ss x) (capacities ss x) := by
  induction ss generalizing x with
  | nil => exact True.intro
  | cons s ss ih =>
    exact And.intro (inRange s.forget x s.symbols h.1) (ih _ h.2)

/-- The final image and all the messages jointly identify the original symbol. -/
theorem decode (ss : List Stage) (x y : Nat) (hx : good ss x) (hy : good ss y)
    (e : endpoint ss x = endpoint ss y) (m : messages ss x = messages ss y) :
    x = y := by
  induction ss generalizing x y with
  | nil => exact e
  | cons s ss ih =>
    rw [messages, messages, List.cons.injEq] at m
    have g := ih _ _ hx.2 hy.2 e m.2
    exact unique s.forget x y s.symbols hx.1 hy.1 g m.1

/- A concrete inverse lookup. If an input code is unused, the
   decoder can return zero. Such a code never occurs on the image. -/
/-- Read a given entry of a fiber, returning zero for an unused index. -/
def lookup (f : Nat -> Nat) (y : Nat) : List Nat -> Nat -> Nat
  | [], _ => 0
  | a::xs, i =>
    if f a = y then
      if i = 0 then a else lookup f y xs (i-1)
    else lookup f y xs i

/-- Lookup recovers the original symbol at its own index. -/
theorem lookupIndex (f : Nat -> Nat) (x : Nat) (xs : List Nat)
    (hx : List.Mem x xs) : lookup f (f x) xs (index f x xs) = x := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    by_cases he : a = x
    . subst a
      simp [lookup, index]
    . have hm : x = a \/ List.Mem x xs := List.mem_cons.mp hx
      have h := ih (hm.resolve_left (Ne.symm he))
      by_cases he' : f a = f x
      . have hi : Not (1 + index f x xs = 0) := by omega
        have hi' : 1 + index f x xs - 1 = index f x xs := by omega
        simp only [lookup, index, he, he', ite_true, ite_false, hi, hi', h]
      . simp [lookup, index, he, he', h]

/-- Decode from the far end of a chain. -/
def receiver : List Stage -> Nat -> List Nat -> Nat
  | [], y, _ => y
  | _::_, _, [] => 0
  | s::ss, y, m::ms => lookup s.forget (receiver ss y ms) s.symbols m

/-- The receiver is a left inverse of the joint encoding on admissible inputs. -/
theorem readBack (ss : List Stage) (x : Nat) (h : good ss x) :
    receiver ss (endpoint ss x) (messages ss x) = x := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    rw [messages, endpoint, receiver, ih (s.forget x) h.2]
    exact lookupIndex s.forget x s.symbols h.1

/-- Two chains that share the same input both recover it. -/
theorem jointRead (left right : List Stage) (x : Nat)
    (hl : good left x) (hr : good right x) :
    (receiver left (endpoint left x) (messages left x),
     receiver right (endpoint right x) (messages right x)) = (x,x) := by
  rw [readBack left x hl, readBack right x hr]

/- Rows are consecutive segment lengths and the log sizes of
   the corresponding suffix alphabets, with denominators cleared. -/
/-- Consecutive segment lengths paired with the logarithmic alphabet sizes. -/
abbrev Rows := List (Prod Int Int)

/-- Total length of the ray. -/
def distance : Rows -> Int
  | [] => 0
  | (l,_)::rs => l + distance rs

/-- Cost of the successive forward transmissions. -/
def supply : Rows -> Int
  | [] => 0
  | (l,s)::rs => l*s + supply rs

/-- Cost of sending the missing fiber indices to the endpoint. -/
def supplement : Rows -> Int -> Int
  | [], _ => 0
  | (l,s)::rs, h => (l+distance rs)*(h-s) + supplement rs s

/-- Forward and supplementary costs add to the full transmission cost. -/
theorem telescope (rs : Rows) (h : Int) :
    supply rs + supplement rs h = distance rs * h := by
  induction rs generalizing h with
  | nil => simp [distance, supply, supplement]
  | cons r rs ih =>
    cases r with
    | mk l s =>
      have a := ih s
      rw [supply, supplement, distance]
      grind

/-- A matching endpoint recovery forces the stated net price on two rays. -/
theorem bothRays (left right : Rows) (h debit value : Int)
    (upper : value <= supply left + supply right - debit)
    (lower : (distance left + distance right)*h - debit <=
      value + supplement left h + supplement right h) :
    value = supply left + supply right - debit := by
  have a := telescope left h
  have b := telescope right h
  rw [Int.add_mul] at lower
  omega

end InformationTheory.FiberCode
