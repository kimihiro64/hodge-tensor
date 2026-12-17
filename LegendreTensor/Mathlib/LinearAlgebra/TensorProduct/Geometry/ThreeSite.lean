/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

/-!
# Prices for three placed labels

Compute the three cut prices, exhibit the minors missed by rank comparisons,
and check a sharp integer balance between precision and discount.
The example comes from OpenAI, Arithmetic tensor geometry, Section 1.
-/

set_option autoImplicit false

namespace TensorGeometry.ThreeSite

/- Concrete arrays. The small wire has alphabet 1,...,n+1.
   Extend it by zero to 0,...,n+1 and pin the unused site at 0. -/
/-- An alphabet with a distinguished zero and at least one other symbol. -/
abbrev Site (n : Nat) := Fin (n+2)
/-- A three-site array with the same alphabet at each site. -/
abbrev Array3 (n : Nat) := Site n -> Site n -> Site n -> Int

/-- The integer indicator of equality on the alphabet. -/
def eqBit {n : Nat} (i j : Site n) : Int := if i = j then 1 else 0

/-- The diagonal tensor for one label shared among three sites. -/
def shared {n : Nat} : Array3 n :=
  fun i j k => eqBit i j * eqBit j k

/-- A wire that uses the nonzero symbols and fixes its first site to zero. -/
def edge {n : Nat} : Array3 n :=
  fun i j k => if i.val = 0 /\ 0 < j.val /\ j = k then 1 else 0

/-- Sum of the three cyclic placements of the wire. -/
def threeWires {n : Nat} : Array3 n :=
  fun i j k => edge i j k + edge j k i + edge k i j

/-- First coordinate of a column in the identity minor of the wire sum. -/
def anchor {n : Nat} (j : Site n) : Site n :=
  if j.val = 0 then Fin.mk 1 (by omega) else Fin.mk 0 (by omega)

/-- Second coordinate of a column in that minor. -/
def mate {n : Nat} (j : Site n) : Site n :=
  if j.val = 0 then Fin.mk 1 (by omega) else j

/-- The shared tensor contains the identity on columns indexed by equal pairs. -/
theorem sharedMinor {n : Nat} (i j : Site n) :
    shared i j j = eqBit i j := by simp [shared, eqBit]

/-- The selected columns of the wire sum recover the full identity. -/
theorem wireMinor {n : Nat} (i j : Site n) :
    threeWires i (anchor j) (mate j) = eqBit i j := by
  by_cases hj : j.val = 0 <;>
    simp only [threeWires, edge, anchor, mate, eqBit, hj, Fin.ext_iff, ite_true,
      ite_false] <;> grind

/-- Rotating the three sites preserves the wire sum. -/
theorem cyclic {n : Nat} (i j k : Site n) :
    threeWires i j k = threeWires j k i := by
  unfold threeWires
  omega

/-- The selected identity minor works at each of the three cuts. -/
theorem threeMinors {n : Nat} (i j : Site n) :
    threeWires i (anchor j) (mate j) = eqBit i j /\
    threeWires (anchor j) (mate j) i = eqBit i j /\
    threeWires (mate j) i (anchor j) = eqBit i j := by
  have h := wireMinor i j
  have h1 := cyclic i (anchor j) (mate j)
  have h2 := cyclic (anchor j) (mate j) i
  exact And.intro h (And.intro (h1.symm.trans h) (h2.symm.trans (h1.symm.trans h)))

/- Coordinates are the half-detour surpluses after clearing a
   common denominator. Lengths are b+c, a+c, a+b. -/
/-- Nonnegative half-detours with positive total after clearing denominators. -/
structure Chart where
  /-- Half the excess length through the first site. -/
  a : Int
  /-- Half the excess length through the second site. -/
  b : Int
  /-- Half the excess length through the third site. -/
  c : Int
  ha : 0 <= a
  hb : 0 <= b
  hc : 0 <= c
  hp : 0 < a+b+c

/-- The half-perimeter in the chosen integer units. -/
def width (p : Chart) := p.a+p.b+p.c

/-- Total weighted length of three pair labels and a common label. -/
def price (p : Chart) (ab ac bc abc : Int) :=
  (p.a+p.b)*ab+(p.a+p.c)*ac+(p.b+p.c)*bc+width p*abc

/-- Express the price as the sum of the cut loads times the half-detours. -/
theorem cutExpansion (p : Chart) (ab ac bc abc : Int) :
    price p ab ac bc abc =
    p.a*(ab+ac+abc)+p.b*(ab+bc+abc)+p.c*(ac+bc+abc) := by
  unfold price width
  grind

/-- Independent labels add their prices. -/
theorem addIndependent (p : Chart) (a b c d e f g h : Int) :
    price p (a+e) (b+f) (c+g) (d+h) =
    price p a b c d + price p e f g h := by
  unfold price
  grind

/-- The smallest half-detour is at most one third of the total. -/
theorem triangleFloor (p : Chart) {r : Int}
    (a : r <= p.a) (b : r <= p.b) (c : r <= p.c) :
    3*r <= width p := by
  unfold width
  omega

/-- Attaining this bound forces equality of all three half-detours. -/
theorem hitsFloor (p : Chart) {r : Int}
    (a : r <= p.a) (b : r <= p.b) (c : r <= p.c) (e : width p = 3*r) :
    p.a = r /\ p.b = r /\ p.c = r := by
  unfold width at e
  omega

/-- The three equal pair labels cost twice as much as one common label. -/
theorem allSides (p : Chart) (bits : Int) :
    price p bits 0 0 0 + price p 0 bits 0 0 + price p 0 0 bits 0 =
      2 * price p 0 0 0 bits := by
  unfold price width
  grind

/- Exact threshold in the three-summand price comparison. -/
/-- The equal-length three-wire envelope first beats the diagonal at dimension 25. -/
theorem threshold {d : Int} (hd : 2 <= d) :
    27*(d-1)*(d-1) < d*d*d <-> 25 <= d := by
  constructor
  . intro h
    by_cases g : d <= 3
    . have e : d = 2 \/ d = 3 := by omega
      rcases e with h2 | h3
      . subst d
        omega
      . subst d
        omega
    . apply Classical.byContradiction
      intro e
      have l := Int.mul_nonneg (show 0 <= 24-d by omega)
        (Int.mul_nonneg (show 0 <= d-3 by omega) (show 0 <= d by omega))
      have q : d*d*d-27*(d-1)*(d-1) =
          -(24-d)*(d-3)*d-18*d-27 := by grind
      grind
  . intro h
    have q : d*d*d-27*(d-1)*(d-1) =
        (d-25)*((d-25)*(d-25)+48*(d-25)+579)+73 := by grind
    have s := Int.mul_nonneg (show 0 <= d-25 by omega) (show 0 <= d-25 by omega)
    have l := Int.mul_nonneg (show 0 <= d-25 by omega)
      (show 0 <= (d-25)*(d-25)+48*(d-25)+579 by omega)
    omega

/- p = precision balance, c = cost balance. Both must be positive. -/
/-- Net divisibility after charging denominators. -/
def precision (u v A B : Int) := v*B-u*A
/-- Geometric saving after paying for corrected copies. -/
def discount (g h A B : Int) := g*A-h*B

/-- The displayed mix equalizes the two reserves. -/
theorem balanced (u v g h : Int) :
    precision u v (v+h) (u+g) = v*g-u*h /\
    discount g h (v+h) (u+g) = v*g-u*h := by
  unfold precision discount
  grind

/-- A dual bound on the reserve common to the two constraints. -/
theorem optimum {u v g h A B r : Int}
    (cost : 0 <= u+v) (saving : 0 <= g+h)
    (hp : r <= precision u v A B) (hc : r <= discount g h A B) :
    (u+v+g+h)*r <= (v*g-u*h)*(A+B) := by
  have a := Int.mul_le_mul_of_nonneg_left hp saving
  have b := Int.mul_le_mul_of_nonneg_left hc cost
  unfold precision at a
  unfold discount at b
  have e : (g+h)*(v*B-u*A)+(u+v)*(g*A-h*B) = (v*g-u*h)*(A+B) := by grind
  have f : (u+v+g+h)*r = (g+h)*r+(u+v)*r := by grind
  omega

/-- Characterize when one positive integer mix satisfies both strict constraints. -/
theorem strictGain {u v g h : Int}
    (hu : 0 <= u) (hv : 0 < v) (hg : 0 < g) (hh : 0 <= h) :
    (Exists fun A : Int => Exists fun B : Int =>
      0 < A /\ 0 < B /\ 0 < precision u v A B /\ 0 < discount g h A B) <->
        u*h < v*g := by
  constructor
  . intro ex
    let A := ex.choose
    let B := ex.choose_spec.choose
    have t : 0 < A /\ 0 < B /\ 0 < precision u v A B /\ 0 < discount g h A B :=
      ex.choose_spec.choose_spec
    have o := optimum (u:=u) (v:=v) (g:=g) (h:=h) (A:=A) (B:=B) (r:=1)
      (by omega) (by omega) (by omega) (by omega)
    apply Classical.byContradiction
    intro w
    have f := Int.mul_nonneg (show 0 <= -(v*g-u*h) by omega)
      (show 0 <= A+B by omega)
    rw [Int.neg_mul] at f
    omega
  . intro gap
    have t := balanced u v g h
    exact Exists.intro (v+h) (Exists.intro (u+g)
      (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (by omega)))))

end TensorGeometry.ThreeSite
