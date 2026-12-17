/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

/-!
# Exterior prime contacts in a square interval

An exterior prime is larger than the length of the interval. It and the
slot each identify the entire contact. The cofactor need not be prime.
-/

set_option autoImplicit false

namespace LegendreTensor.ExteriorContact

/-- An exterior prime and its positive cofactor in the open square interval. -/
structure Contact (n : Nat) where
  /-- Prime larger than the interval length. -/
  p : Nat
  /-- Cofactor of the prime in the marked slot. -/
  q : Nat
  exterior : 2*n < p
  prime : 1 < p /\ (forall a b : Nat, Dvd.dvd p (a*b) -> Dvd.dvd p a \/ Dvd.dvd p b)
  low : n*n < p*q
  high : p*q <= n*n+2*n

variable {n : Nat}

/-- The integer marked by this contact. -/
def slot (i : Contact n) := i.p*i.q

/-- An exterior prime leaves a cofactor no larger than the square root parameter. -/
theorem short (i : Contact n) : i.q <= n := by
  apply Classical.byContradiction
  intro e
  have a := Nat.mul_le_mul (show 2*n+1 <= i.p from i.exterior)
    (show n+1 <= i.q by omega)
  have b : (2*n+1)*(n+1) = 2*(n*n)+3*n+1 := by grind
  have c := i.high
  omega

/-- Two contacts with the same exterior prime have the same cofactor. -/
theorem sameColumn (i j : Contact n) (hp : i.p = j.p) : i.q = j.q := by
  have step (x y : Contact n) (hx : x.p = y.p) : y.q <= x.q := by
    apply Classical.byContradiction
    intro e
    have a := Nat.mul_le_mul_left x.p (show x.q+1 <= y.q by omega)
    rw [Nat.mul_add, Nat.mul_one] at a
    have b := y.high
    rw [<- hx] at b
    have c := x.low
    have d := x.exterior
    omega
  exact Nat.le_antisymm (step j i hp.symm) (step i j hp)

/-- A slot cannot have two different exterior prime owners. -/
theorem sameSlot (i j : Contact n) (h : slot i = slot j) : i.p = j.p := by
  have step (x y : Contact n) (he : slot x = slot y) : x.p <= y.p := by
    have d : Dvd.dvd x.p (y.p*y.q) := by
      change Dvd.dvd x.p (slot y)
      rw [<- he]
      exact Nat.dvd_mul_right _ _
    have c := x.prime.2 y.p y.q d
    have b := y.low
    have hy : 0 < y.q := by
      by_cases hz : y.q = 0
      . rw [hz, Nat.mul_zero] at b
        omega
      . omega
    rcases c with a | a
    . exact Nat.le_of_dvd (by have := y.exterior; omega) a
    . have := Nat.le_of_dvd hy a
      have := x.exterior
      have := short y
      omega
  exact Nat.le_antisymm (step i j h) (step j i h.symm)

/-- The exterior prime determines its full contact. -/
theorem extContact (i j : Contact n) (h : i.p = j.p) : i = j := by
  have hq := sameColumn i j h
  cases i
  cases j
  simp only [Contact.mk.injEq]
  exact And.intro h hq

/- The two coordinate relabellings recover the block and its inner
   diagonal on every subtensor selected by zeroing coefficients. -/
open Classical in
/-- The weighted incidence array in relabelled slot and prime coordinates. -/
noncomputable def entry (c : Contact n -> Int) (i j : Contact n) (q : Nat) : Int :=
  if Exists fun k : Contact n => slot k = slot i /\ k.p = j.p /\ k.q = q
  then c i else 0

open Classical in
/-- The relabelled array is diagonal within each cofactor block. -/
theorem blockForm (c : Contact n -> Int) (i j : Contact n) (q : Nat) :
    entry c i j q = if i = j /\ i.q = q then c i else 0 := by
  have hb : (Exists fun k : Contact n => slot k = slot i /\ k.p = j.p /\ k.q = q)
      <-> i = j /\ i.q = q := by
    constructor
    . intro h
      have t := h.choose_spec
      have f := extContact h.choose i (sameSlot _ _ t.1)
      rw [f] at t
      exact And.intro (extContact _ _ t.2.1) t.2.2
    . intro h
      exact Exists.intro i (And.intro rfl (And.intro (congrArg Contact.p h.1) h.2))
  unfold entry
  simp only [hb]

end LegendreTensor.ExteriorContact
