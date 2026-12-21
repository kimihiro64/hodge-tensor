/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.WeierstrassProducts

/-!
# Relations under a change of quadratic equation

Use pairs for expressions a + b y with y central and y^2 = q. The
coefficients need not commute with one another. In a sum of products
that vanishes, changing q leaves a single ordered sum of products of
the y coefficients. This gives a test after a second homomorphism,
including when the coefficients belong to a graded ring. The final
specialization uses a dual support condition on Laurent labels.
-/

set_option autoImplicit false

namespace DoubleCover

variable {R S T I : Type*} [Semiring R] [Semiring S] [Semiring T]

/-- A row of ordered products reduced to the basis 1,y. -/
def row (s : Finset I) (q : R) (x z : I -> Prod R R) : Prod R R :=
  (s.sum fun i => (x i).1 * (z i).1 + (x i).2 * (z i).2 * q,
   s.sum fun i => (x i).1 * (z i).2 + (x i).2 * (z i).1)

/-- Apply a coefficient map without choosing an image for the generator. -/
def onPair (f : RingHom R S) (x : Prod R R) : Prod S S := (f x.1, f x.2)

/-- The coefficient of the change of equation. -/
def overlap (s : Finset I) (x z : I -> Prod R R) : R :=
  s.sum fun i => (x i).2 * (z i).2

variable (s : Finset I) (q : R) (x z : I -> Prod R R)

/-- A change of equation affects only the constant component. -/
theorem row_add (d : R) :
    row s (q + d) x z = row s q x z + (overlap s x z * d, 0) := by
  simp only [row, overlap, mul_add, <- add_assoc, Finset.sum_add_distrib,
    Finset.sum_mul, Prod.mk_add_mk, add_zero]

/-- The reduction is natural in the coefficients. -/
theorem row_map (f : RingHom R S) :
    row s (f q) (fun i => onPair f (x i)) (fun i => onPair f (z i)) =
      onPair f (row s q x z) := by
  simp only [row, onPair, map_sum, map_add, map_mul]

/-- Compute the lifted relation exactly, without dividing by a
deformation parameter or requiring each central summand to vanish. -/
theorem row_lift (h : row s q x z = 0) (f : RingHom R S) (d : S) :
    row s (f q + d) (fun i => onPair f (x i)) (fun i => onPair f (z i)) =
      (f (overlap s x z) * d, 0) := by
  rw [row_add, row_map, h]
  change (f 0, f 0) + _ = _
  simp only [onPair, overlap, map_sum, map_mul, map_zero, Prod.mk_add_mk, zero_add]

/-- The map on pairs here is just a coefficient observation. It need
not extend to a homomorphism on the changed quadratic algebra. -/
theorem observed_row (h : row s q x z = 0) (f : RingHom R S) (g : RingHom S T) (d : S) :
    onPair g (row s (f q + d) (fun i => onPair f (x i)) (fun i => onPair f (z i))) =
      ((s.sum fun i => g (f (x i).2) * g (f (z i).2)) * g d, 0) := by
  rw [row_lift s q x z h]
  simp only [onPair, overlap, map_sum, map_zero, map_mul]

/-- An entire lifted row vanishes after observation when either
coefficient on each incident edge is invisible. -/
theorem observed_row_zero (h : row s q x z = 0) (f : RingHom R S) (g : RingHom S T)
    (kill : forall i, Membership.mem s i ->
      g (f (x i).2) = 0 \/ g (f (z i).2) = 0) (d : S) :
    onPair g (row s (f q + d) (fun i => onPair f (x i)) (fun i => onPair f (z i))) = 0 := by
  rw [observed_row s q x z h]
  have hv : (s.sum fun i => g (f (x i).2) * g (f (z i).2)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rcases kill i hi with h1 | h2
    next => rw [h1, zero_mul]
    next => rw [h2, mul_zero]
  rw [hv, zero_mul]
  rfl

open WeierstrassProducts

/-- The jet and pole cutoffs leave no test label when the pole budget
covers all jets and the twist covers every permitted pole. Only
negative Laurent powers need an a priori bound on the pole. -/
theorem discarded_of_twist {p n m i e a : Int}
    (hp : 2 * m - 1 <= p) (hn : 2 * p <= n)
    (he : 0 <= e) (he' : e <= 1)
    (ha : a < 0 -> 2 * i + 3 * e <= p) :
    discarded p n m i e a := by
  unfold discarded
  omega

/-- A support criterion for all negative grades, applied to the
left coefficients after deleting the generator of degree (3,6,1).
The grade predicate is on the observed ring. No support condition
on the right coefficients or the deformation is needed. -/
theorem observed_row_zero_of_support (h : row s q x z = 0)
    (f : RingHom R S) (g : RingHom S T) (H : Int -> Int -> Int -> T -> Prop)
    (support : forall (p n m : Int) (t : T), 0 < p -> 0 <= m ->
      H (-p) (-n) (-m) t -> Not (t = 0) ->
      exists i e a : Int, 0 <= e /\ e <= 1 /\
        (a < 0 -> 2 * i + 3 * e <= p) /\ Not (discarded p n m i e a))
    (grade : forall i, Membership.mem s i ->
      exists k : Int, 0 <= k /\ H (-3) (-(k + 6)) (-1) (g (f (x i).2))) (d : S) :
    onPair g (row s (f q + d) (fun i => onPair f (x i)) (fun i => onPair f (z i))) = 0 := by
  apply observed_row_zero s q x z h
  intro i hi
  apply Or.inl
  refine (grade i hi).elim fun k hk => ?_
  by_contra hne
  refine (support 3 (k + 6) 1 _ (by decide) (by decide) hk.2 hne).elim fun r ex => ?_
  refine ex.elim fun e ex' => ?_
  refine ex'.elim fun a ha => ?_
  exact ha.2.2.2 (discarded_of_twist (by decide) (by omega) ha.1 ha.2.1 ha.2.2.1)

end DoubleCover
