/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Ring.Basic

/-!
# Recovering a quotient and an auxiliary map from alternating data

Over a commutative ring a unit entry of an alternating form can be
normalized to one. The Plucker relations then reconstruct a surjection
to the free plane. A second family of equations, linear in a mixed
pairing, reconstructs an auxiliary map to the same plane. No entry
involving two auxiliary inputs has to be guessed.

Two such quotients are related by a unique change of coordinates
even when the determinant is written in different trivializations.
The same change transports the auxiliary map.
-/

set_option autoImplicit false

namespace AlternatingPivot

variable {R V U : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

/-- The oriented area form in the two output coordinates. -/
def area (x y : Prod R R) : R := x.1 * y.2 - x.2 * y.1

/-- A unit pivot suffices over rings with zero divisors. -/
theorem normalize (w : LinearMap.BilinForm R V) (p q : V)
    (h : IsUnit (w p q)) : exists q' : V, w p q' = 1 := by
  refine h.exists_left_inv.elim fun a ha => Exists.intro (HSMul.hSMul a q) ?_
  rw [map_smul, smul_eq_mul, ha]

/-- A quotient in the frame of a normalized pivot. -/
def plane (w : LinearMap.BilinForm R V) (p q : V) :
    LinearMap (RingHom.id R) V (Prod R R) :=
  (w.flip q).prod (w p)

/-- Coordinates determined by pairing with the pivot vectors. -/
def recover (l : LinearMap (RingHom.id R) U (LinearMap (RingHom.id R) V R))
    (p q : V) : LinearMap (RingHom.id R) U (Prod R R) :=
  (l.flip q).prod (-(l.flip p))

/-- Explicit linear section of a quotient in the pivot frame. -/
def frame (R : Type*) [CommRing R] [Module R V] (p q : V) :
    LinearMap (RingHom.id R) (Prod R R) V :=
  (LinearMap.fst R R R).smulRight p + (LinearMap.snd R R R).smulRight q

theorem plane_frame (w : LinearMap.BilinForm R V) (alt : w.IsAlt)
    (p q : V) (pivot : w p q = 1) (x : Prod R R) :
    plane w p q (frame R p q x) = x := by
  change (w (HSMul.hSMul x.1 p + HSMul.hSMul x.2 q) q,
    w p (HSMul.hSMul x.1 p + HSMul.hSMul x.2 q)) = x
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    alt.self_eq_zero, pivot, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]

omit [AddCommGroup V] [Module R V] in
/-- Agreement against every output of a surjection determines a vector. -/
theorem area_ext (b : V -> Prod R R) (onto : Function.Surjective b)
    {s t : Prod R R} (h : forall x, area s (b x) = area t (b x)) : s = t := by
  apply Prod.ext
  next =>
    refine (onto (0, 1)).elim fun x hx => ?_
    simpa [hx, area] using h x
  next =>
    refine (onto (1, 0)).elim fun x hx => ?_
    simpa [hx, area] using h x

/-- The two alternating relations are necessary and sufficient.
The same normalized pair works for every auxiliary input. -/
theorem realize_iff (w : LinearMap.BilinForm R V) (alt : w.IsAlt)
    (l : LinearMap (RingHom.id R) U (LinearMap (RingHom.id R) V R))
    (p q : V) (pivot : w p q = 1) :
    And (forall i j x y : V,
        w x j * w i y - w i x * w y j = w i j * w x y)
      (forall i j x : V, forall t : U,
        l t j * w i x + l t i * w x j = w i j * l t x) <->
    exists b : LinearMap (RingHom.id R) V (Prod R R),
      exists u : LinearMap (RingHom.id R) U (Prod R R),
      And (Function.Surjective b)
        (And (forall x y, area (b x) (b y) = w x y)
          (forall t x, area (u t) (b x) = l t x)) := by
  constructor
  next =>
    intro h
    refine Exists.intro (plane w p q) (Exists.intro (recover l p q)
      (And.intro (fun x => Exists.intro (frame R p q x) (plane_frame w alt p q pivot x))
        (And.intro ?_ ?_)))
    next =>
      intro x y
      change w x q * w p y - w p x * w y q = w x y
      simpa only [pivot, one_mul] using h.1 p q x y
    next =>
      intro t x
      change l t q * w p x - -l t p * w x q = l t x
      rw [neg_mul, sub_neg_eq_add]
      simpa only [pivot, one_mul] using h.2 p q x t
  next =>
    intro h
    refine h.elim fun b hb => hb.elim fun u hu => And.intro ?_ ?_
    next =>
      intro i j x y
      simp only [<- hu.2.1, area]
      ring1
    next =>
      intro i j x t
      simp only [<- hu.2.1, <- hu.2.2, area]
      ring1

/-- A common nonzero factor in the minors can be cancelled on an
integral chart, even at points where the factor is not a unit. -/
theorem plucker_of_scaled [IsDomain R] (w : LinearMap.BilinForm R V)
    (r s : V -> R) (d : R) (hd : Not (d = 0))
    (minors : forall x y, d * w x y = r x * s y - r y * s x) (i j x y : V) :
    w x j * w i y - w i x * w y j = w i j * w x y := by
  refine (mul_eq_mul_left_iff.mp ?_).resolve_right (mul_ne_zero hd hd)
  rw [show d * d * (w x j * w i y - w i x * w y j) =
      (d * w x j) * (d * w i y) - (d * w i x) * (d * w y j) by ring1,
    show d * d * (w i j * w x y) = (d * w i j) * (d * w x y) by ring1]
  simp only [minors]
  ring1

/-- Fix a nonzero mixed pairing first. The equations for the quotient
form are now linear, as the quadratic relations follow automatically. -/
theorem realize_of_mixed [IsDomain R] (w : LinearMap.BilinForm R V)
    (alt : w.IsAlt)
    (l : LinearMap (RingHom.id R) U (LinearMap (RingHom.id R) V R))
    (p q : V) (pivot : w p q = 1) (t : U) (a : V) (nz : Not (l t a = 0))
    (mixed : forall i j x : V, forall v : U,
      l v j * w i x + l v i * w x j = w i j * l v x) :
    exists b : LinearMap (RingHom.id R) V (Prod R R),
      exists u : LinearMap (RingHom.id R) U (Prod R R),
      And (Function.Surjective b)
        (And (forall x y, area (b x) (b y) = w x y)
          (forall v x, area (u v) (b x) = l v x)) := by
  apply (realize_iff w alt l p q pivot).mp
  refine And.intro (plucker_of_scaled w (fun i => w i a) (l t) (l t a) nz ?_) mixed
  intro x y
  rw [mul_comm, <- mixed x y a t, <- alt.neg_eq y a]
  ring1

omit [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U] in
/-- The common factor for a realized pair of rows is the determinant
of the two auxiliary images. -/
theorem scaled_minors (b : V -> Prod R R) (u : U -> Prod R R)
    (w : V -> V -> R) (l : U -> V -> R)
    (main : forall x y, area (b x) (b y) = w x y)
    (mixed : forall t x, area (u t) (b x) = l t x) (r s : U) (x y : V) :
    area (u r) (u s) * w x y = l r x * l s y - l r y * l s x := by
  simp only [<- main, <- mixed, area]
  ring1

/-- Conversely, one equality of scaled alternating forms gives the
mixed equations for every input in the span of the two chosen rows. -/
theorem mixed_of_minors [IsDomain R] (w : LinearMap.BilinForm R V)
    (l : LinearMap (RingHom.id R) U (LinearMap (RingHom.id R) V R))
    (r s : U) (generate : forall v, exists a b : R,
      v = HSMul.hSMul a r + HSMul.hSMul b s)
    (d : R) (hd : Not (d = 0))
    (minors : forall x y, d * w x y = l r x * l s y - l r y * l s x)
    (i j x : V) (t : U) :
    l t j * w i x + l t i * w x j = w i j * l t x := by
  refine (generate t).elim fun a ha => ha.elim fun b ht => ?_
  refine (mul_eq_mul_left_iff.mp ?_).resolve_right hd
  rw [mul_add, mul_left_comm d (l t j), mul_left_comm d (l t i),
    <- mul_assoc d (w i j), minors, minors, minors, ht]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring1

/-- Local reconstruction from the two rows alone after removing a
common factor. Only the quotient form needs a unit pivot. -/
theorem realize_of_minors [IsDomain R] (w : LinearMap.BilinForm R V)
    (alt : w.IsAlt)
    (l : LinearMap (RingHom.id R) U (LinearMap (RingHom.id R) V R))
    (p q : V) (pivot : w p q = 1)
    (r s : U) (generate : forall v, exists a b : R,
      v = HSMul.hSMul a r + HSMul.hSMul b s)
    (d : R) (hd : Not (d = 0))
    (minors : forall x y, d * w x y = l r x * l s y - l r y * l s x) :
    exists b : LinearMap (RingHom.id R) V (Prod R R),
      exists u : LinearMap (RingHom.id R) U (Prod R R),
      And (Function.Surjective b)
        (And (forall x y, area (b x) (b y) = w x y)
          (forall v x, area (u v) (b x) = l v x)) :=
  (realize_iff w alt l p q pivot).mp
    (And.intro (plucker_of_scaled w (l r) (l s) d hd minors)
      (mixed_of_minors w l r s generate d hd minors))

variable {b c : LinearMap (RingHom.id R) V (Prod R R)}
    {s : LinearMap (RingHom.id R) (Prod R R) V}

/-- Transport the whole quotient using any right inverse. The
determinant may have been rescaled on the second chart. -/
theorem change_apply (hc : Function.Surjective c) (hs : forall x, b (s x) = x)
    (d : R) (scale : forall x y, area (c x) (c y) = d * area (b x) (b y)) (v : V) :
    c (s (b v)) = c v := by
  apply area_ext c hc
  intro y
  rw [scale, scale, hs]

omit [AddCommGroup U] [Module R U] in
/-- The same transport is forced on all compatible mixed rows. -/
theorem change_aux (hc : Function.Surjective c) (hs : forall x, b (s x) = x)
    (d : R) (scale : forall x y, area (c x) (c y) = d * area (b x) (b y))
    (u v : U -> Prod R R)
    (row : forall t y, area (v t) (c y) = d * area (u t) (b y)) (t : U) :
    c (s (u t)) = v t := by
  apply area_ext c hc
  intro y
  rw [scale, row, hs]

/-- A unit rescaling of the determinant gives a linear equivalence.
The formula also specifies its action on inputs outside a chosen
generating set. -/
theorem chart_equiv (hb : Function.Surjective b) (hc : Function.Surjective c)
    (hs : forall x, b (s x) = x)
    (t : LinearMap (RingHom.id R) (Prod R R) V) (ht : forall x, c (t x) = x)
    (d : R) (unit : IsUnit d)
    (scale : forall x y, area (c x) (c y) = d * area (b x) (b y)) :
    exists f : LinearEquiv (RingHom.id R) (Prod R R) (Prod R R),
      And (forall x, f x = c (s x)) (forall y, f (b y) = c y) := by
  refine unit.exists_left_inv.elim fun a ha => ?_
  have rev (x y : V) : area (b x) (b y) = a * area (c x) (c y) := by
    rw [scale, <- mul_assoc, ha, one_mul]
  have forward : LinearMap.comp (c.comp s) (b.comp t) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change c (s (b (t x))) = x
    rw [change_apply hc hs d scale, ht]
  have backward : LinearMap.comp (b.comp t) (c.comp s) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change b (t (c (s x))) = x
    rw [change_apply hb ht a rev, hs]
  exact Exists.intro (LinearEquiv.ofLinearMap (c.comp s) (b.comp t) forward backward)
    (And.intro (fun _ => rfl) (change_apply hc hs d scale))

/-- Maps carrying the same quotient to a new one agree. In particular
this compares the direct and composite changes on a triple overlap. -/
theorem change_unique (hb : Function.Surjective b)
    (f g : Prod R R -> Prod R R) (eq : forall x, f (b x) = g (b x)) :
    f = g := by
  funext y
  exact (hb y).elim fun x hx => by rw [<- hx, eq]

end AlternatingPivot
