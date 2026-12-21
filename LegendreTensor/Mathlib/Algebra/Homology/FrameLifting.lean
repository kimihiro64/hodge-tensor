/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.Abel

/-!
# Lifting the kernel of a framed presentation

Use one ring for matrices on double overlaps and one on triple overlaps.
The three homomorphisms restrict to the first two, last two and outer
indices, respectively. Products of rings over the intersections allow the
entries on different intersections to vary.
-/

set_option autoImplicit false

namespace Matrix.Overlap

variable {R S : Type*} [CommRing R] [CommRing S]
variable {m n : Type*} [Fintype m] [Fintype n]
variable (L Rr H : RingHom R S)

/-- Failure of the transition equation on triple intersections. -/
def defect (a : Matrix m m R) : Matrix m m S :=
  a.map L * a.map Rr - a.map H

/-- The degree-one differential for maps between two systems of frames. -/
def boundary (a : Matrix m m R) (d : Matrix n n R) (s : Matrix m n R) :
    Matrix m n S :=
  a.map L * s.map Rr + s.map L * d.map Rr - s.map H

/-- A change of frames allowed in the chosen infinitesimal layer. -/
def small (I : Ideal R) (s : Matrix m n R) : Prop :=
  forall i j, Membership.mem I (s i j)

/-- The transition matrices lift with their lower-order values fixed. -/
def lifts (I : Ideal R) (a : Matrix m m R) : Prop :=
  exists s : Matrix m m R, small I s /\ defect L Rr H (a + s) = 0

/-- Joint conditions on both diagonal errors and the off-diagonal
blocks. The last column is a prescribed factorization of the defect. -/
theorem paired_iff (a : Matrix m m R) (b : Matrix m n R)
    (v : Matrix n m R) (d e : Matrix n n R) (w : Matrix m n S) :
    defect L Rr H (fromBlocks a b v d) =
      fromBlocks 0 w 0 (defect L Rr H e) <->
    defect L Rr H a + b.map L * v.map Rr = 0 /\
      boundary L Rr H a d b = w /\ boundary L Rr H d a v = 0 /\
      v.map L * b.map Rr + defect L Rr H d = defect L Rr H e := by
  simp only [defect, boundary, fromBlocks_map, fromBlocks_multiply, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add, fromBlocks_inj]
  rw [add_right_comm (a.map L * a.map Rr), add_comm (v.map L * a.map Rr),
    add_assoc (v.map L * b.map Rr)]

/-- For a small change the first-order expression is exact. -/
theorem defect_add (I : Ideal R)
    (sq : forall x y, Membership.mem I x -> Membership.mem I y -> L x * Rr y = 0)
    (a s : Matrix m m R) (hs : small I s) :
    defect L Rr H (a + s) = defect L Rr H a + boundary L Rr H a a s := by
  have h0 : s.map L * s.map Rr = 0 := by
    ext i j
    rw [mul_apply]
    exact Finset.sum_eq_zero fun k _ => sq _ _ (hs i k) (hs k j)
  simp only [defect, boundary, Matrix.map_add _ (_root_.map_add _), Matrix.add_mul,
    Matrix.mul_add, h0]
  abel

/-- After matching the two defects, the remaining obstruction is
the product of the extension block and the lower-left error. -/
theorem lifts_iff_boundary (I : Ideal R)
    (sq : forall x y, Membership.mem I x -> Membership.mem I y -> L x * Rr y = 0)
    (a : Matrix m m R) (b : Matrix m n R) (v : Matrix n m R)
    (d e : Matrix n n R) (w : Matrix m n S)
    (pair : defect L Rr H (fromBlocks a b v d) =
      fromBlocks 0 w 0 (defect L Rr H e)) :
    lifts L Rr H I a <->
      exists s : Matrix m m R, small I s /\
        boundary L Rr H a a s = b.map L * v.map Rr := by
  have eq := (paired_iff L Rr H a b v d e w).mp pair
  unfold lifts
  apply exists_congr
  intro s
  apply and_congr_right
  intro hs
  rw [defect_add L Rr H I sq a s hs, <- eq.1, add_right_inj]

/-- The residual v is a cocycle and its product in the opposite order
is already a boundary. This alone does not settle the kernel equation. -/
theorem residual_of_pair (a : Matrix m m R) (b : Matrix m n R)
    (v : Matrix n m R) (d e : Matrix n n R) (w : Matrix m n S)
    (pair : defect L Rr H (fromBlocks a b v d) =
      fromBlocks 0 w 0 (defect L Rr H e)) :
    boundary L Rr H d a v = 0 /\
      boundary L Rr H e d (e - d) = v.map L * b.map Rr := by
  have eq := (paired_iff L Rr H a b v d e w).mp pair
  refine And.intro eq.2.2.1 ?_
  have h : boundary L Rr H e d (e - d) = defect L Rr H e - defect L Rr H d := by
    simp only [boundary, defect, Matrix.map_sub _ (_root_.map_sub _), Matrix.mul_sub,
      Matrix.sub_mul]
    abel
  rw [h, <- eq.2.2.2, add_sub_cancel_right]

/-- If the lower-left residual is a coboundary, change the top-left
transitions by the negative of the extension block times the vertex
correction. The last hypothesis follows from square-zero multiplication
when the upper-right error and the vertex correction are infinitesimal. -/
theorem lifts_of_vertex_correction (I : Ideal R)
    (sq : forall x y, Membership.mem I x -> Membership.mem I y -> L x * Rr y = 0)
    (a : Matrix m m R) (b : Matrix m n R) (v : Matrix n m R)
    (d e : Matrix n n R) (w : Matrix m n S)
    (pair : defect L Rr H (fromBlocks a b v d) =
      fromBlocks 0 w 0 (defect L Rr H e))
    (z : Matrix n m R) (hz : small I z)
    (ends : z.map H = z.map Rr)
    (cob : v.map Rr = d.map Rr * z.map Rr - z.map L * a.map Rr)
    (kill : w * z.map Rr = 0) :
    lifts L Rr H I a := by
  apply (lifts_iff_boundary L Rr H I sq a b v d e w pair).mpr
  refine Exists.intro (-(b * z)) (And.intro ?_ ?_)
  next =>
    intro i j
    rw [neg_apply, mul_apply]
    apply Submodule.neg_mem
    exact Submodule.sum_mem I fun k _ => I.mul_mem_left _ (hz k j)
  next =>
    have h := (paired_iff L Rr H a b v d e w).mp pair
    rw [<- h.2.1] at kill
    unfold boundary at kill
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc] at kill
    have hw := sub_eq_zero.mp kill
    have neg (f : RingHom R S) : (-(b * z)).map f = -(b.map f * z.map f) := by
      rw [Matrix.map_neg f (_root_.map_neg f), Matrix.map_mul]
    simp only [boundary, neg,
      Matrix.mul_neg, Matrix.neg_mul, ends, cob, Matrix.mul_sub, Matrix.mul_assoc]
    rw [<- hw]
    abel

section Three

/-- A pair of consecutive unipotent entries. -/
def upper (x y : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, x, 0; 0, 1, y; 0, 0, 1]

/-- Add a fourth coordinate whose path cancels the cup product. -/
def extended (x y u z : R) : Matrix (Sum (Fin 3) Unit) (Sum (Fin 3) Unit) R :=
  fromBlocks (upper x y) (Matrix.of fun i _ => ![u, 0, 0] i)
    (Matrix.of fun _ j => ![0, 0, -z] j) 1

/-- The mixed term can make the extended transitions glue exactly. -/
theorem defect_extended (x y u z : R)
    (hx : L x + Rr x = H x) (hy : L y + Rr y = H y)
    (hu : L u + Rr u = H u) (hz : L z + Rr z = H z)
    (cup : L x * Rr y = L u * Rr z) :
    defect L Rr H (extended x y u z) = 0 := by
  rw [defect, extended, sub_eq_zero, fromBlocks_map, fromBlocks_map, fromBlocks_map,
    fromBlocks_multiply, fromBlocks_inj]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  all_goals
    apply Matrix.ext
    simp [upper, Fin.forall_fin_succ, Matrix.mul_apply,
      Fin.sum_univ_three, cup]
  next => rw [add_comm, hx, add_comm, hy]; exact And.intro rfl rfl
  next => rw [add_comm, hu]
  next => rw [<- hz]; abel

/-- Only the top-right entry can obstruct the three-dimensional lift.
This holds for arbitrary matrix corrections. -/
theorem upper_lifts_iff (I : Ideal R)
    (sq : forall r s, Membership.mem I r -> Membership.mem I s -> L r * Rr s = 0)
    (x y : R) (hx : L x + Rr x = H x) (hy : L y + Rr y = H y)
    (left : forall s, Membership.mem I s -> L x * Rr s = 0)
    (right : forall s, Membership.mem I s -> L s * Rr y = 0) :
    lifts L Rr H I (upper x y) <->
      exists w, Membership.mem I w /\ L w + Rr w + L x * Rr y = H w := by
  constructor
  next =>
    intro h
    refine h.elim fun s hs => Exists.intro (s 0 2) (And.intro (hs.1 0 2) ?_)
    have he := hs.2
    rw [defect_add L Rr H I sq _ _ hs.1] at he
    have q := congrArg (fun a => a 0 2) he
    simp [defect, boundary, upper, Matrix.mul_apply, Fin.sum_univ_three,
      left _ (hs.1 1 2), right _ (hs.1 0 1)] at q
    apply sub_eq_zero.mp
    rw [<- q]
    abel
  next =>
    intro h
    refine h.elim fun w hw => ?_
    let s : Matrix (Fin 3) (Fin 3) R := !![0, 0, w; 0, 0, 0; 0, 0, 0]
    have hs : small I s := by
      simp [small, Fin.forall_fin_succ, s, hw.1]
    refine Exists.intro s (And.intro hs ?_)
    rw [defect_add L Rr H I sq _ _ hs]
    apply Matrix.ext
    simp [Fin.forall_fin_succ, defect, boundary, upper,
      Matrix.mul_apply, Fin.sum_univ_three, s, <- hx, <- hy, <- hw.2]
    refine And.intro (And.intro ?_ ?_) ?_ <;> abel

/-- The two orders of a pair of generators have the same composite.
The extended matrices satisfy both relations, while the reduction of
the kernel cannot be lifted even by unrestricted changes in (t^2). -/
theorem commuting_pair_obstruction (t : R) (ht : t ^ 3 = 0) (ht2 : Not (t ^ 2 = 0)) :
    let l : RingHom (Prod R (Prod R R)) R := RingHom.fst _ _
    let r : RingHom (Prod R (Prod R R)) R := (RingHom.fst _ _).comp (RingHom.snd _ _)
    let k : RingHom (Prod R (Prod R R)) R := (RingHom.snd _ _).comp (RingHom.snd _ _)
    let F := l.prod r
    let G := r.prod l
    let J := k.prod k
    let I := Ideal.span {((t ^ 2, t ^ 2, t ^ 2) : Prod R (Prod R R))}
    let x := ((t, 0, t) : Prod R (Prod R R))
    let y := ((0, t, t) : Prod R (Prod R R))
    let u := ((1, 0, 1) : Prod R (Prod R R))
    let z := ((0, t ^ 2, t ^ 2) : Prod R (Prod R R))
    Membership.mem I z /\ defect F G J (extended x y u z) = 0 /\
      Not (lifts F G J I (upper x y)) := by
  intro l r k F G J I x y u z
  have fc (a b c : R) : F (a,b,c) = (a,b) := rfl
  have gc (a b c : R) : G (a,b,c) = (b,a) := rfl
  have jc (a b c : R) : J (a,b,c) = (c,c) := rfl
  have hx : F x + G x = J x := by simp [x, fc, gc, jc]
  have hy : F y + G y = J y := by simp [y, fc, gc, jc]
  refine And.intro ?_ (And.intro ?_ ?_)
  next =>
    apply Ideal.mem_span_singleton.mpr
    exact Exists.intro (0,1,1) (by simp [z])
  next =>
    apply defect_extended F G J x y u z hx hy
    next => simp [u, fc, gc, jc]
    next => simp [z, fc, gc, jc]
    next => simp [x, y, u, z, fc, gc, pow_two]
  next =>
    have sq (a b) (ha : Membership.mem I a) (hb : Membership.mem I b) :
        F a * G b = 0 := by
      refine (Ideal.mem_span_singleton.mp ha).elim fun c hc => ?_
      refine (Ideal.mem_span_singleton.mp hb).elim fun d hd => ?_
      rw [hc, hd, _root_.map_mul, _root_.map_mul, mul_mul_mul_comm, fc, gc]
      have h4 : t ^ 2 * t ^ 2 = 0 := by
        rw [<- pow_add, show 2 + 2 = 3 + 1 from rfl, pow_succ, ht, zero_mul]
      simp [h4]
      exact zero_mul _
    have left (a) (ha : Membership.mem I a) : F x * G a = 0 := by
      refine (Ideal.mem_span_singleton.mp ha).elim fun c hc => ?_
      rw [hc, _root_.map_mul, <- mul_assoc, gc]
      have h3 : t * t ^ 2 = 0 := by rw [<- pow_succ', ht]
      simp [x, fc, h3]
      exact zero_mul _
    have right (a) (ha : Membership.mem I a) : F a * G y = 0 := by
      refine (Ideal.mem_span_singleton.mp ha).elim fun c hc => ?_
      rw [hc, _root_.map_mul, mul_right_comm, fc]
      have h3 : t ^ 2 * t = 0 := by rw [<- pow_succ, ht]
      simp [y, gc, h3]
      exact zero_mul _
    intro h
    refine ((upper_lifts_iff F G J I sq x y hx hy left right).mp h).elim fun w hw => ?_
    have eq := hw.2
    let w1 := w.1
    let w2 := w.2.1
    let w3 := w.2.2
    rw [show w = (w1,w2,w3) from rfl] at eq
    simp [x, y, fc, gc, jc] at eq
    have e : w1 + w2 + t * t = w1 + w2 + 0 := by
      rw [eq.1, add_zero, add_comm w1 w2, eq.2]
    exact ht2 (by rw [pow_two, add_left_cancel e])

end Three

end Matrix.Overlap
