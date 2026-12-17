/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

/-!
# Lower certificates for coordinate wire covers

A three-colour allocation simultaneously bounds monochrome wires and
mixed pairs. The lower bound allows covers with repeated cells.
-/

set_option autoImplicit false

namespace TensorGeometry.WireCover

/-- Three nonnegative prices respecting both singleton and mixed capacities. -/
structure Dual (k a b c x y z : Int) where
  /-- Price of a red cell. -/
  u : Int
  /-- Price of a green cell. -/
  v : Int
  /-- Price of a blue cell. -/
  w : Int
  su : 0 <= u
  sv : 0 <= v
  sw : 0 <= w
  ca : u <= a
  cb : v <= b
  cc : w <= c
  mx : v+w <= x
  my : u+w <= y
  mz : u+v <= z
  exactSum : u+v+w = k

variable {k a b c x y z : Int}

/-- Allocate a requested total among the three feasible intervals. -/
def pack (ha : max 0 (k-x) <= a) (hb : max 0 (k-y) <= b)
    (hc : max 0 (k-z) <= c)
    (lo : max 0 (k-x) + max 0 (k-y) + max 0 (k-z) <= k)
    (hi : k <= a+b+c) : Dual k a b c x y z :=
  let u := min a (k - max 0 (k-y) - max 0 (k-z))
  let v := min b (k - u - max 0 (k-z))
  { u := u, v := v, w := k-u-v
    su := by omega
    sv := by omega
    sw := by omega
    ca := by omega
    cb := by omega
    cc := by omega
    mx := by omega
    my := by omega
    mz := by omega
    exactSum := by omega }

/-- The three interval tests and their sum constraints characterize feasibility. -/
theorem packIff :
    Nonempty (Dual k a b c x y z) <->
    max 0 (k-x) <= a /\ max 0 (k-y) <= b /\ max 0 (k-z) <= c /\
    max 0 (k-x) + max 0 (k-y) + max 0 (k-z) <= k /\ k <= a+b+c := by
  constructor
  . intro hd
    cases hd with
    | intro d =>
      cases d
      omega
  . intro h
    exact Nonempty.intro (pack h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

/- A piece counts supported entries of each colour. Its cost may
   exceed the bound. Coordinate singletons are monochrome wires. -/
/-- A finite cover assembled from monochrome wires and pairs of different colours. -/
inductive Cover (a b c x y z : Int) : Int -> Int -> Int -> Int -> Prop
  | empty : Cover a b c x y z 0 0 0 0
  | red {t p} (ht : 0 <= t) (hp : t*a <= p) : Cover a b c x y z t 0 0 p
  | green {t p} (ht : 0 <= t) (hp : t*b <= p) : Cover a b c x y z 0 t 0 p
  | blue {t p} (ht : 0 <= t) (hp : t*c <= p) : Cover a b c x y z 0 0 t p
  | gb {p} (hp : x <= p) : Cover a b c x y z 0 1 1 p
  | rb {p} (hp : y <= p) : Cover a b c x y z 1 0 1 p
  | rg {p} (hp : z <= p) : Cover a b c x y z 1 1 0 p
  | join {i j l p m n r q}
      (f : Cover a b c x y z i j l p) (g : Cover a b c x y z m n r q) :
      Cover a b c x y z (i+m) (j+n) (l+r) (p+q)

/-- Every cover pays at least the sum of its assigned weights. -/
theorem paid (d : Dual k a b c x y z) {i j l p : Int}
    (h : Cover a b c x y z i j l p) :
    i*d.u + j*d.v + l*d.w <= p := by
  induction h with
  | empty => simp
  | red ht hp => simpa using Int.le_trans (Int.mul_le_mul_of_nonneg_left d.ca ht) hp
  | green ht hp => simpa using Int.le_trans (Int.mul_le_mul_of_nonneg_left d.cb ht) hp
  | blue ht hp => simpa using Int.le_trans (Int.mul_le_mul_of_nonneg_left d.cc ht) hp
  | gb hp => simpa using Int.le_trans d.mx hp
  | rb hp => simpa using Int.le_trans d.my hp
  | rg hp => simpa using Int.le_trans d.mz hp
  | join _ _ ih jh =>
    simp only [Int.add_mul]
    omega

/-- Covering each colour at least the requested number of times gives the dual bound. -/
theorem lower (d : Dual k a b c x y z) {i j l p n : Int}
    (h : Cover a b c x y z i j l p) (hi : n <= i) (hj : n <= j) (hl : n <= l) :
    n*k <= p := by
  have f := paid d h
  have a1 := Int.mul_le_mul_of_nonneg_right hi d.su
  have a2 := Int.mul_le_mul_of_nonneg_right hj d.sv
  have a3 := Int.mul_le_mul_of_nonneg_right hl d.sw
  rw [<- d.exactSum, Int.mul_add, Int.mul_add]
  omega

end TensorGeometry.WireCover
